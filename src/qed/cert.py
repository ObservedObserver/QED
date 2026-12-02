"""Translate a closed witness schema into Lean declarations and audit the targets."""

from __future__ import annotations

import hashlib
import itertools
import json
import re
import shutil
import tempfile
from contextlib import nullcontext
from pathlib import Path

from . import audit, paths
from .evidence import read_object
from .proc import file_lock
from .runtime import atomic_write


MAX_GRAPH_ORDER = 128
MAX_GRAPH_EDGES = 8192  # Per graph or edge-match list.
MAX_RATIONAL_NODES = 512  # Across all assumptions and the claim, including leaves.


# ASCII identifier tokens in Lean 4.36's parser table, plus module-header keywords.
KEYWORDS = set("""
Prop Sort StateRefT Type abbrev add_decl_doc all as assert_not_exists assert_not_imported at attribute axiom
bif binder_predicate break builtin_cbv_simproc builtin_cbv_simproc_decl builtin_dsimproc builtin_dsimproc_decl
builtin_grind_propagator builtin_initialize builtin_simproc builtin_simproc_decl by by_elab calc catch
cbv_eval cbv_simproc cbv_simproc_decl class coinductive coinductive_fixpoint continue dbg_trace
declare_bitwise_int_theorems declare_bitwise_uint_theorems declare_command_config_elab
declare_command_config_elab_legacy declare_config_elab declare_config_elab_legacy declare_core_config_elab
declare_decidable_int_quantifiers declare_decidable_uint_quantifiers declare_eval_bin declare_eval_bin_bitwise
declare_eval_bin_bool_pred declare_int_theorems declare_simp_like_tactic declare_sint_simprocs
declare_syntax_cat declare_term_config_elab declare_uint_simprocs declare_uint_theorems decreasing_by def
def_eval_config_item deprecated_module deprecated_syntax deriving do docs_to_verso dsimproc dsimproc_decl elab
elab_rules elab_stx_quot else end eval_prec eval_prio example exists export extends finally for forall from
fun generalizing grind_annotated grind_pattern grind_propagator have haveI hiding idbg if import in include
include_str inductive inductive_fixpoint inferInstanceAs infix infixl infixr init_grind_norm init_quot
initialize instance leading_parser let letI let_delayed let_expr let_fun let_tmp local logNamedError
logNamedErrorAt logNamedWarning logNamedWarningAt macro macro_rules match match_expr matches max_prec meta
mod_cast module monotonicity_by mut mutual namespace nat_lit no_index nofun nomatch noncomputable nonrec
norm_cast_add_elim notation omit opaque open partial partial_fixpoint postfix prefix prelude private protected
public recall recommended_spelling register_builtin_option register_error_explanation register_grind_attr
register_label_attr register_linter_set register_option register_parser_alias register_simp_attr
register_sym_dsimp register_sym_simp register_sym_simp_attr register_tactic_tag renaming repeat reprove return
run_cmd run_elab run_meta scoped seal section set_library_suggestions set_option show show_panel_widgets
show_term show_term_elab simproc simproc_decl sorry structure suffices syntax tactic_alt tactic_extension
tactic_name tactic_tag termination_by test_extern then theorem throwError throwErrorAt throwNamedError
throwNamedErrorAt trailing_parser try unif_hint universe unless unlock_limits unsafe unseal until using
variable where while with with_annotate_term with_weak_namespace without_expected_type
""".split())
# Names used in generated code and by the audit's environment dump.
RESERVED = set("""
adjacencyRows Init Lean Std Lake QedAuditTmp Nat Int Fin Bool Prop Type True False Nonempty List Array Prod
ExactRat SimpleGraphFin GraphIso EdgeHypomorphic Edge deleteEdge IsCanonEdge deg degCount
adjTriples vertexTri totalTri perm_finRange reindex_count reindex_sum deg_eq_of_iso
degCount_eq_of_iso totalTri_eq_of_iso not_iso_of_degCount_ne not_iso_of_totalTri_ne
edgeFwd edgeInv toFun invFun left_inv right_inv map_adj adj symm loopless num den den_pos
admit native_decide sorryAx true false decide lt le eqv add sub mul abs neg
""".split())


def identifier(value):
    if (not isinstance(value, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", value)
            or value in KEYWORDS or value in RESERVED):
        raise ValueError(f"invalid or reserved Lean identifier: {value!r}")
    return value


def fields(obj, required, optional=()):
    if not isinstance(obj, dict) or not set(required) <= obj.keys() <= set(required) | set(optional):
        raise ValueError(f"expected an object with fields {', '.join(required)}")


def sequence(value, label, length=None):
    if not isinstance(value, list) or length is not None and len(value) != length:
        suffix = "" if length is None else f" of length {length}"
        raise ValueError(f"{label}: expected a list{suffix}")
    return value


def integer(value, label, minimum=None, limit=None):
    if type(value) is not int:
        raise ValueError(f"{label}: expected an integer")
    if minimum is not None and value < minimum or limit is not None and value >= limit:
        raise ValueError(f"{label}: integer out of range")
    return value


def edge(value, n):
    a, b = [integer(v, "vertex", 0, n) for v in sequence(value, "edge", 2)]
    if a == b:
        raise ValueError("a simple graph cannot contain a self-loop")
    return min(a, b), max(a, b)


def template(name):
    return (paths.LEAN_HELPERS / f"Cert{name}.lean.tmpl").read_text().rstrip()


def graph(name, edges, n):
    literals = ", ".join(str(edge(entry, n)) for entry in edges)
    return f"""private def {name}_edges : List (Nat × Nat) := [{literals}]

private def {name}_rows := adjacencyRows {n} {name}_edges (by decide)

def {name} : SimpleGraphFin {n} where
  adj u v := ({name}_rows.getD u.val 0).testBit v.val
  symm := by decide
  loopless := by decide"""


def iso(name, g, h, perm, n):
    fwd = [integer(v, "perm", 0, n) for v in sequence(perm, "perm", n)]
    inv = [0] * n
    for i, value in enumerate(fwd):
        inv[value] = i
    # A duplicate leaves a total inverse candidate. Lean checks both inverse laws.
    def table(values):
        return f"(#[{', '.join(map(str, values))}] : Array (Fin {n})).getD v.val 0"

    return f"""def {name} : GraphIso {g} {h} where
  toFun v := {table(fwd)}
  invFun v := {table(inv)}
  left_inv := by decide
  right_inv := by decide
  map_adj := by decide"""


def non_iso(prefix, invariant):
    if not isinstance(invariant, dict):
        raise ValueError("invariant: expected an object")
    if invariant.get("kind") == "degree_multiplicity":
        fields(invariant, ("kind", "degree"))
        degree = integer(invariant["degree"], "degree", 0)
        lemma = f"not_iso_of_degCount_ne {degree}"
    elif invariant.get("kind") == "triangle_count":
        fields(invariant, ("kind",))
        lemma = "not_iso_of_totalTri_ne"
    else:
        raise ValueError("unknown graph invariant")
    return f"""theorem {prefix}_not_iso : ¬ Nonempty (GraphIso {prefix}_G {prefix}_H) :=
  {lemma} (by decide)"""


def edge_deck(prefix, entries, n):
    g, h = f"{prefix}_G", f"{prefix}_H"
    sources, images, cards = [], [], []
    for i, match in enumerate(sequence(entries, "edge_matches")):
        fields(match, ("edge_g", "edge_h", "perm"))
        source, image = edge(match["edge_g"], n), edge(match["edge_h"], n)
        sources.append(source)
        images.append(image)
        cards.append(iso(f"{prefix}_card_{i}", f"(deleteEdge {g} {source})",
                         f"(deleteEdge {h} {image})", match["perm"], n))

    def edge_map(name, keys, values):
        pairs = ", ".join(f"({a}, {b})" for a, b in zip(keys, values))
        return f"""def {prefix}_{name} (e : Edge {n}) : Edge {n} :=
  (([{pairs}] : List (Edge {n} × Edge {n})).lookup e).getD (0, 0)"""

    parts = [edge_map("edgeFwd", sources, images), edge_map("edgeInv", images, sources), *cards]
    # All listed rows must themselves be genuine, even a redundant row never selected by lookup.
    proof = [f"theorem {prefix}_edge_hypomorphic : EdgeHypomorphic {g} {h} := by"]
    for graph_name, endpoints in ((g, sources), (h, images)):
        literals = ", ".join(map(str, endpoints))
        proof.append(f"  have : ([{literals}] : List (Edge {n})).Nodup := by decide")
        for e in endpoints:
            proof.append(f"  have : IsCanonEdge {graph_name} {e} := by decide")
    proof.append(f"  refine ⟨{prefix}_edgeFwd, {prefix}_edgeInv, ?_, ?_, ?_, ?_, ?_⟩")
    proof.extend(["  · rintro ⟨u, v⟩; decide +revert"] * 4)
    cases = " ∨ ".join([*(f"e = {e}" for e in sources), "False"])
    proof.extend([f"  · have covered : ∀ e : Edge {n}, IsCanonEdge {g} e → {cases} := by",
                  "      rintro ⟨u, v⟩; decide +revert", "    intro e he"])
    patterns = " | ".join(["rfl"] * len(cards) + ["impossible"])
    proof.append(f"    rcases covered e he with {patterns}")
    proof.extend(f"    · exact ⟨{prefix}_card_{i}⟩" for i in range(len(cards)))
    proof.append("    · exact impossible.elim")
    parts.append("\n".join(proof))
    return parts


def graphs(w, kind, prefix):
    extra = ("perm",) if kind == "graph-iso" else ("invariant",)
    if kind == "graph-edge-hypomorphic":
        extra += ("edge_matches",)
    fields(w, ("n", "graph_g", "graph_h", *extra), ("description",))
    n = integer(w["n"], "n", 1)
    if n > MAX_GRAPH_ORDER:
        raise ValueError(f"n exceeds graph order limit {MAX_GRAPH_ORDER}")
    for key in ("graph_g", "graph_h", "edge_matches"):
        if key not in w:
            continue
        if len(sequence(w[key], key)) > MAX_GRAPH_EDGES:
            raise ValueError(f"{key} exceeds edge limit {MAX_GRAPH_EDGES}")
    g, h = f"{prefix}_G", f"{prefix}_H"
    library = [template("Graph")]
    parts = [graph(g, w["graph_g"], n), graph(h, w["graph_h"], n)]
    if kind == "graph-iso":
        parts.extend([iso(f"{prefix}_map", g, h, w["perm"], n),
                      f"theorem {prefix}_iso : Nonempty (GraphIso {g} {h}) := ⟨{prefix}_map⟩"])
        return library, parts, ["iso"]
    library.append(template("Invariant"))
    parts.append(non_iso(prefix, w["invariant"]))
    targets = ["not_iso"]
    if kind == "graph-edge-hypomorphic":
        library.append(template("Edge"))
        parts.extend(edge_deck(prefix, w["edge_matches"], n))
        parts.append(f"""theorem {prefix}_counterexample :
    EdgeHypomorphic {g} {h} ∧ ¬ Nonempty (GraphIso {g} {h}) :=
  ⟨{prefix}_edge_hypomorphic, {prefix}_not_iso⟩""")
        targets.extend(["edge_hypomorphic", "counterexample"])
    return library, parts, targets


def rational(value):
    num, den = sequence(value, "rat", 2)
    return f"(⟨{integer(num, 'num')}, {integer(den, 'den', 1)}, by decide⟩ : ExactRat)"


def expression_program(root, variables, budget):
    """Validate the tree within the remaining budget and return its postfix instructions."""
    pending = [root]
    program = []
    while pending:
        if len(program) >= budget:
            raise ValueError(f"rational expressions exceed node limit {MAX_RATIONAL_NODES}")
        node = pending.pop()
        if not isinstance(node, dict) or len(node) != 1:
            raise ValueError("expected an expression with exactly one operator")
        op, arg = next(iter(node.items()))
        if op == "rat":
            arg = rational(arg)
        elif op == "var":
            if identifier(arg) not in variables:
                raise ValueError(f"undeclared variable: {arg}")
        elif op in ("neg", "abs"):
            pending.append(arg)
            arg = 1
        elif op in ("add", "sub", "mul"):
            pending.extend(sequence(arg, op, 2))
            arg = 2
        else:
            raise ValueError(f"unknown rational expression operator: {op}")
        program.append((op, arg))
    program.reverse()
    return program


def emit_expression(program, definitions, prefix):
    # Each operation becomes a shallow definition with just its free variables.
    stack = []
    for op, arg in program:
        if op == "rat":
            stack.append((arg, set()))
        elif op == "var":
            stack.append((arg, {arg}))
        else:
            operands = stack[-arg:]
            del stack[-arg:]
            variables = set().union(*(names for _, names in operands))
            names = " ".join(sorted(variables))
            binders = f" ({names} : ExactRat)" if names else ""
            # User identifiers start with a letter, so none can shadow this helper.
            name = f"_{prefix}_expr_{len(definitions)}"
            body = " ".join(term for term, _ in operands)
            definitions.append(f"private def {name}{binders} : ExactRat := ExactRat.{op} {body}")
            stack.append((f"({name} {names})" if names else name, variables))
    return stack[0][0]


def comparison(op, a, b):
    if op in (">", ">="):
        a, b = b, a
    relation = {"<": "lt", ">": "lt", "<=": "le", ">=": "le", "==": "eqv", "!=": "eqv"}[op]
    return f"({'¬ ' if op == '!=' else ''}ExactRat.{relation} {a} {b})"


def rationals(w, prefix):
    fields(w, ("variables", "assumptions", "refuted_claim"), ("description",))
    variables = w["variables"]
    if not isinstance(variables, dict):
        raise ValueError("variables: expected an object")
    inputs = sequence(w["assumptions"], "assumptions")
    budget = MAX_RATIONAL_NODES
    programs = []
    for node in itertools.chain(inputs, [w["refuted_claim"]]):
        fields(node, ("op", "lhs", "rhs"))
        op = node["op"]
        if op not in ("<", "<=", ">", ">=", "==", "!="):
            raise ValueError(f"unknown comparison: {op!r}")
        lhs = expression_program(node["lhs"], variables, budget)
        budget -= len(lhs)
        rhs = expression_program(node["rhs"], variables, budget)
        budget -= len(rhs)
        programs.append((op, lhs, rhs))
    generated = {f"{prefix}_{suffix}" for suffix in ("types", "assumptions", "claim", "witness_assumptions",
                                                       "witness_refutes", "not_forall")}
    ordered = sorted(variables)
    for var in ordered:
        identifier(var)
        if var in generated:
            raise ValueError(f"variable conflicts with generated names: {var}")
    names = " ".join(ordered)
    binders = f" ({names} : ExactRat)" if names else ""
    args = " " + names if names else ""
    point = "".join(" " + rational(variables[var]) for var in ordered)
    definitions = []
    comparisons = [comparison(op, emit_expression(lhs, definitions, prefix), emit_expression(rhs, definitions, prefix))
                   for op, lhs, rhs in programs]
    claim = comparisons.pop()
    assumptions = " ∧ ".join(comparisons)
    forall = f"∀{binders}, " if names else ""
    parts = [*definitions, f"def {prefix}_assumptions{binders} : Prop :=\n  {assumptions or 'True'}",
             f"def {prefix}_claim{binders} : Prop :=\n  {claim}",
             f"""theorem {prefix}_witness_assumptions : {prefix}_assumptions{point} := by
  unfold {prefix}_assumptions
  decide +kernel""",
             f"""theorem {prefix}_witness_refutes : ¬ {prefix}_claim{point} := by
  unfold {prefix}_claim
  decide +kernel""",
             f"""theorem {prefix}_not_forall : ¬ ({forall}{prefix}_assumptions{args} → {prefix}_claim{args}) :=
  fun h => {prefix}_witness_refutes (h{point} {prefix}_witness_assumptions)"""]
    return [template("Rat")], parts, ["witness_assumptions", "witness_refutes", "not_forall"]


def generate(args):
    ns, prefix = identifier(args.namespace), identifier(args.prefix)
    w = read_object(Path(args.witness))
    index = args.from_falsify_index
    if index is not None:
        if "verdict" in w and (w["verdict"] != "counterexample_found" or w.get("errors", []) != []):
            raise ValueError("falsify log must report counterexample_found with no errors")
        entries = sequence(w.get("counterexamples"), "counterexamples")
        w = entries[integer(index, "counterexample index", 0, len(entries))]
        if isinstance(w, dict):
            w = w.get("witness", w)
    if not isinstance(w, dict) or "description" in w and not isinstance(w["description"], str):
        raise ValueError("expected a witness object with optional text description")
    library, parts, targets = rationals(w, prefix) if args.kind == "rational-ineq" else graphs(w, args.kind, prefix)
    digest = hashlib.sha256(json.dumps(w, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    header = f"/-! witness_sha256: {digest} -/"
    helpers = f"{prefix}_types"
    source = "\n\n".join([header, f"namespace {ns}", f"namespace {helpers}", *library,
                           f"end {helpers}", f"open {helpers}", *parts, f"end {ns}"]) + "\n"
    return source, {"witness_sha256": digest, "theorems": [f"{ns}.{prefix}_{t}" for t in targets]}


def module_path(project, module):
    candidates = {src.joinpath(*module.split(".")).with_suffix(".lean")
                  for root, src in audit.lib_roots(project, require_config=True) if module == root or module.startswith(root + ".")}
    if len(candidates) != 1:
        raise ValueError(f"{module}: expected a module under a unique lean_lib root")
    path = candidates.pop()
    if not path.resolve().is_relative_to(project) or path.is_symlink():
        raise ValueError("module path must resolve inside the project")
    return path


def verify(args, source, metadata):
    module = args.module if args.module is not None else ("Research.CertCheck" if args.project else "CertCheck")
    for part in module.split("."):
        identifier(part)
    integer(args.timeout, "timeout", 1)
    location = nullcontext(args.project) if args.project else tempfile.TemporaryDirectory(prefix="qed-cert-")
    with location as directory:
        project = Path(directory).resolve()
        if not args.project:
            root = module.split(".")[0]
            (project / "lakefile.toml").write_text(f'name = "certificate"\n\n[[lean_lib]]\nname = "{root}"\n')
            shutil.copyfile(paths.TEMPLATES / "lean-project/lean-toolchain", project / "lean-toolchain")
        elif not any((project / name).is_file() for name in ("lakefile.toml", "lakefile.lean")):
            raise ValueError("--project must name a Lake project")
        # Serialize concurrent forced replacements through the audit of the exact emitted bytes.
        with file_lock(project / ".lake/qed-cert.lock"):
            with file_lock(project / ".lake/qed-audit.lock"):
                dest = (module_path(project, module) if args.project else
                        project.joinpath(*module.split(".")).with_suffix(".lean"))
                if dest.exists() and not args.force:
                    raise ValueError(f"{module} already exists (use --force to replace it)")
                dest.parent.mkdir(parents=True, exist_ok=True)
                atomic_write(dest, source)
            report = audit.audit_project(project, metadata["theorems"], use_lock=False,
                                         targets_only=True, timeout=args.timeout)
            if report["ok"] and (report["source_hashes"].get(module) != hashlib.sha256(source.encode()).hexdigest()
                                 or any(t["module"] != module for t in report["targets"])):
                raise ValueError("audit resolved targets to a different certificate module")
    report.update(metadata)
    if args.report_dir:
        audit.write_reports(report, Path(args.report_dir))
    return report


def cmd_cert(args):
    try:
        source, metadata = generate(args)
        if args.action == "emit":
            dest = Path(args.out)
            if dest.suffix != ".lean":
                raise ValueError("--out must name a .lean file")
            dest.parent.mkdir(parents=True, exist_ok=True)
            atomic_write(dest, source)
            result = {"ok": True, "out": str(dest), **metadata}
            message, code = f"Emitted {dest}", 0
        else:
            result = verify(args, source, metadata)
            message = audit.render_text(result)
            code = {"ACCEPTED": 0, "REJECTED": 1, "INCOMPLETE": 2}[result["verdict"]]
    except (OSError, ValueError, RecursionError, OverflowError, MemoryError) as exc:
        error = str(exc) or type(exc).__name__
        result = {"ok": False, "error": error}
        message, code = f"qed cert: {error}", 2
    print(json.dumps(result, indent=2) if args.json else message)
    return code
