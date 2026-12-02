"""Witness schema, kernel certificates, and the handoff from reproducible searches."""

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from helpers import ROOT, LeanCase, cli_json, mock_replay
from qed import cert
from qed.proc import run


def claw(n):
    star = [[0, 1], [0, 2], [0, 3]]
    triangle = [[0, 1], [0, 2], [1, 2]]
    permutations = [[2, 3, 0, 1], [1, 0, 3, 2], [0, 1, 2, 3]]
    matches = [{"edge_g": e, "edge_h": f, "perm": p + list(range(4, n))}
               for e, f, p in zip(star, triangle, permutations)]
    return {"n": n, "graph_g": star, "graph_h": triangle, "edge_matches": matches,
            "invariant": {"kind": "degree_multiplicity", "degree": 3}}


def cube():
    perm = [3, 1, 0, 6, 7, 4, 5, 2]
    edges = [[u, u ^ bit] for u in range(8) for bit in (1, 2, 4) if u < u ^ bit]
    return {"n": 8, "graph_g": edges, "graph_h": [[perm[u], perm[v]] for u, v in edges], "perm": perm}


def regular():
    return {"n": 6, "graph_g": [[v, (v + 1) % 6] for v in range(6)],
            "graph_h": [[0, 1], [1, 2], [2, 0], [3, 4], [4, 5], [5, 3]],
            "invariant": {"kind": "triangle_count"}}


def inequality():
    x, y = {"var": "x"}, {"var": "y"}
    half, zero, bound = {"rat": [1, 2]}, {"rat": [0, 1]}, {"rat": [21, 100]}
    value = {"abs": {"sub": [{"add": [x, {"mul": [y, half]}]}, {"mul": [half, y]}]}}
    return {"variables": {"x": [-1, 5], "y": [3, 10]}, "assumptions": [
        {"op": "<", "lhs": x, "rhs": zero}, {"op": "<=", "lhs": zero, "rhs": y},
        {"op": ">", "lhs": y, "rhs": zero}, {"op": "!=", "lhs": y, "rhs": x},
        {"op": "==", "lhs": {"neg": x}, "rhs": {"abs": x}}],
        "refuted_claim": {"op": ">=", "lhs": value, "rhs": bound}}


class Schema(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.witness = Path(temp.name) / "w.json"
        self.dest = self.witness.with_suffix(".lean")

    def emit(self, kind, w, *flags):
        self.witness.write_text(w if isinstance(w, str) else json.dumps(w))
        return cli_json("cert", "emit", "--kind", kind, "--witness", str(self.witness), "--out", str(self.dest), *flags)

    def invalid(self, kind, w, *flags):
        rc, result = self.emit(kind, w, *flags)
        self.assertEqual(rc, 2, result)
        self.assertFalse(result["ok"])
        self.assertTrue(result["error"])
        self.assertFalse(self.dest.exists())

    def test_graph_resource_limits_before_emission(self):
        with patch.object(cert, "graph", side_effect=AssertionError("graph emission started")):
            self.invalid("graph-non-iso", {**regular(), "n": 10**9})
            with patch.object(cert, "MAX_GRAPH_ORDER", 5):
                self.invalid("graph-non-iso", regular())
            with patch.object(cert, "MAX_GRAPH_EDGES", 3):
                for key in ("graph_g", "graph_h", "edge_matches"):
                    with self.subTest(key=key):
                        w = claw(4)
                        w[key].append(w[key][0])
                        self.invalid("graph-edge-hypomorphic", w)

    def test_rational_node_budget_spans_assumptions_and_claim(self):
        leaf = {"rat": [0, 1]}
        comparison = {"lhs": {"neg": leaf}, "rhs": leaf, "op": "<"}
        w = {"variables": {}, "assumptions": [comparison], "refuted_claim": comparison}
        with patch.object(cert, "MAX_RATIONAL_NODES", 5):
            self.invalid("rational-ineq", w)
        with patch.object(cert, "MAX_RATIONAL_NODES", 6):
            self.assertEqual(self.emit("rational-ineq", w)[0], 0)

    def test_refuse_unsuccessful_indexed_falsify_logs(self):
        for verdict, errors in (("error", []), ("no_counterexample", []),
                                ("counterexample_found", ["failed case"]), ("counterexample_found", None)):
            with self.subTest(verdict=verdict, errors=errors):
                self.witness.write_text(json.dumps({"verdict": verdict, "errors": errors, "counterexamples": [cube()]}))
                rc, result = cli_json("cert", "verify", "--kind", "graph-iso", "--witness", str(self.witness),
                                      "--from-falsify-index", "0")
                self.assertEqual(rc, 2, result)
                self.assertIn("counterexample_found", result["error"])

    def test_strict_json_and_graph_schema(self):
        for key, value in (("n", True), ("n", 0), ("graph_g", [[2, 2]]), ("graph_g", [[0, 8]]),
                           ("graph_h", [[True, 2]]), ("perm", [0] * 7), ("perm", [True] * 8),
                           ("perm", [8] * 8), ("perm", [2.0] * 8)):
            with self.subTest(key=key, value=value):
                self.invalid("graph-iso", {**cube(), key: value})
        for token in ("NaN", "Infinity", "-Infinity", "1e999"):
            self.invalid("graph-iso", json.dumps(cube()).replace('"n": 8', f'"n": {token}'))
        self.invalid("graph-iso", json.dumps(cube()).replace('"n": 8', '"n": 4, "n": 8'))
        self.invalid("graph-non-iso", {**regular(), "invariant": {"kind": "degree_multiplicity", "degree": True}})

    def test_rational_schema_and_identifiers(self):
        for value in ([1, 0], [1, -2], [2, True], [False, 5], [1, 1.25], [2]):
            self.invalid("rational-ineq", {**inequality(), "variables": {"x": value, "y": [1, 5]}})
        for expr in ({"div": []}, {"var": "undeclared"}, {"var": "x", "rat": [1, 2]}, {"add": [{}]}):
            w = inequality()
            w["refuted_claim"]["lhs"] = expr
            self.invalid("rational-ineq", w)
        for name in ("x : Nat := sorry", "sorry", "def", "ExactRat", "GraphIso", "SimpleGraphFin",
                     "EdgeHypomorphic", "module", "termination_by"):
            for flag in ("--prefix", "--namespace"):
                self.invalid("graph-iso", cube(), flag, name)
            self.invalid("rational-ineq", {**inequality(), "variables": {name: [1, 2]}})
        self.witness.write_text(json.dumps(cube()))
        for module in ("../Escaped", "A..B", "A.sorry", "GraphIso", "A.x : Nat"):
            rc, report = cli_json("cert", "verify", "--kind", "graph-iso", "--witness", str(self.witness),
                                  "--module", module)
            self.assertEqual(rc, 2, report)

    def test_emit_schema_valid_bad_math_and_provenance(self):
        cases = [("graph-iso", {**cube(), "perm": [0] * 8}), ("graph-edge-hypomorphic", {**claw(4), "edge_matches": []}),
                 ("graph-non-iso", {**regular(), "graph_h": regular()["graph_g"]}), ("rational-ineq", inequality())]
        for kind, w in cases:
            rc, info = self.emit(kind, w)
            self.assertEqual(rc, 0, info)
            source = self.dest.read_text()
            canonical = json.dumps(w, sort_keys=True, separators=(",", ":")).encode()
            self.assertEqual(info["witness_sha256"], hashlib.sha256(canonical).hexdigest())
            self.assertIn(info["witness_sha256"], source)
            self.assertNotRegex(source, r"\b(sorry|admit|axiom|native_decide|unsafe|Mathlib)\b")
            for entry in (w, {"witness": w}):
                rc, replay = self.emit(kind, {"counterexamples": [None, entry]}, "--from-falsify-index", "1")
                self.assertEqual((rc, replay["witness_sha256"], self.dest.read_text()), (0, info["witness_sha256"], source))
        self.dest.unlink()
        for index in ("-1", "1"):
            self.invalid("graph-iso", {"counterexamples": [cube()]}, "--from-falsify-index", index)


class Certificates(LeanCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.witness = self.root / "w.json"

    def verify(self, kind, w, *flags, verdict="ACCEPTED"):
        self.witness.write_text(json.dumps(w))
        code, report = cli_json("cert", "verify", "--kind", kind, "--witness", str(self.witness), *flags)
        self.assertEqual((code, report.get("verdict")), ({"ACCEPTED": 0, "REJECTED": 1, "INCOMPLETE": 2}[verdict], verdict),
                         report.get("diagnostics") or report)
        self.assertEqual(report["ok"], verdict == "ACCEPTED")
        checks = {c["id"]: c for c in report["checks"]}
        self.assertEqual(checks["source_scan"]["status"], "pass")
        if verdict == "ACCEPTED":
            self.assertEqual({c["status"] for c in checks.values()}, {"pass"})
            self.assertTrue(checks["kernel_replay"]["passed"])
            self.assertTrue(all(set(t["axioms"]) <= set(report["standard_axioms"]) for t in report["targets"]))
            self.assertEqual(report["mathlib"], None)
        elif verdict == "REJECTED":
            self.assertEqual(checks["build"]["status"], "fail", report)
            self.assertTrue(any(d["severity"] == "error" for d in report["diagnostics"]))
        return report

    def test_claw_smoke_with_real_replay_and_reports(self):
        report = self.verify("graph-edge-hypomorphic", claw(4), "--report-dir", str(self.root))
        self.assertEqual({t["name"] for t in report["targets"]},
                         {"Research.cert_edge_hypomorphic", "Research.cert_not_iso", "Research.cert_counterexample"})
        self.assertEqual(json.loads((self.root / "audit.json").read_bytes()), report)
        self.assertIn("kernel_replay", (self.root / "audit.md").read_text())

    def test_scale_and_regular_graphs(self):
        self.verify("graph-edge-hypomorphic", claw(8))
        self.verify("graph-iso", cube())
        self.verify("graph-non-iso", regular())

    def test_exact_rational_refutation(self):
        result = self.verify("rational-ineq", inequality(), "--module", "Trials.Point", "--namespace", "Example", "--prefix", "tight")
        self.assertEqual(result["theorems"], ["Example.tight_witness_assumptions", "Example.tight_witness_refutes",
                                               "Example.tight_not_forall"])

    def test_deep_rational_refutation(self):
        expr = {"var": "x"}
        for _ in range(160):
            expr = {"neg": expr}
        w = {"variables": {"x": [2, 4]}, "assumptions": [],
             "refuted_claim": {"lhs": expr, "rhs": {"rat": [1, 2]}, "op": "<"}}
        self.verify("rational-ineq", w)

    def test_clean_indexed_falsify_log(self):
        w = {"verdict": "counterexample_found", "counterexamples": [{"witness": inequality()}]}
        self.verify("rational-ineq", w, "--from-falsify-index", "0")
        self.verify("rational-ineq", {**w, "errors": []}, "--from-falsify-index", "0")

    def test_canonical_graph_edges_preserve_input_multiplicity(self):
        w = {"n": 2, "graph_g": [[1, 0]], "graph_h": [[0, 1]], "perm": [0, 1]}
        self.verify("graph-iso", w)
        for key, edges in (("graph_g", [[0, 1], [0, 1]]), ("graph_h", [[0, 1], [1, 0]])):
            with self.subTest(key=key):
                report = self.verify("graph-iso", {**w, key: edges}, verdict="REJECTED")
                self.assertTrue(any("Nodup" in d["message"] for d in report["diagnostics"]))

    def certificate_project(self, config):
        project = self.root / "project"
        project.mkdir()
        (project / "lean-toolchain").write_bytes((ROOT / "templates/lean-project/lean-toolchain").read_bytes())
        (project / "lakefile.toml").write_text('name = "local"\n' + config + '\n[[lean_lib]]\nname = "Research"\n')
        return project

    def test_target_only_clean_preserves_prebuilt_executable(self):
        project = self.certificate_project('[[lean_exe]]\nname = "app"\nroot = "Main"\n')
        (project / "Main.lean").write_text('def main : IO Unit := IO.println "hello"\n')
        build = run(["lake", "build", "app"], cwd=project, timeout=60)
        self.assertTrue(build.ok, build.text)
        exe = project / ".lake/build/bin/app"
        original = exe.read_bytes()
        self.verify("rational-ineq", inequality(), "--project", str(project))
        self.assertEqual(exe.read_bytes(), original)

    def test_custom_build_directory_recompiles_and_replays(self):
        project = self.certificate_project('buildDir = "artifacts"\n')
        flags = ["--project", str(project)]
        self.verify("rational-ineq", inequality(), *flags)
        olean = project / "artifacts/lib/lean/Research/CertCheck.olean"
        # Keep the first inode live so it cannot be reused after unlinking.
        with olean.open("rb") as first:
            before = os.fstat(first.fileno())
            result = self.verify("rational-ineq", inequality(), *flags, "--force")
            after = olean.stat()
            self.assertNotEqual(before.st_ino, after.st_ino)
            self.assertGreater(after.st_mtime_ns, before.st_mtime_ns)
        replay = next(c for c in result["checks"] if c["id"] == "kernel_replay")
        self.assertEqual(replay["passed"], ["Research.CertCheck"])

    def test_permutation_tampering(self):
        for i in (0, 1):
            w = cube()
            if i:
                w["perm"][0], w["perm"][1] = w["perm"][1], w["perm"][0]
            else:
                w["perm"][0] = w["perm"][1]
            self.verify("graph-iso", w, verdict="REJECTED")

    def test_edge_tampering(self):
        for change in ("missing", "nonedge", "duplicate", "wrong card"):
            with self.subTest(change=change):
                w = claw(4)
                matches = w["edge_matches"]
                if change == "missing":
                    matches.pop()
                elif change == "nonedge":
                    matches[0]["edge_h"] = [0, 3]
                elif change == "duplicate":
                    matches.append(matches[0])
                else:
                    matches[0]["perm"] = list(range(4))
                self.verify("graph-edge-hypomorphic", w, verdict="REJECTED")

    def test_invariant_tampering(self):
        w = regular()
        self.verify("graph-non-iso", {**w, "graph_g": w["graph_h"]}, verdict="REJECTED")
        w["invariant"] = {"kind": "degree_multiplicity", "degree": 2}
        self.verify("graph-non-iso", w, verdict="REJECTED")

    def test_rational_tampering(self):
        for x in ([1, 5], [-21, 100]):
            w = inequality()
            w["variables"]["x"] = x
            self.verify("rational-ineq", w, verdict="REJECTED")

    def test_existing_project_root_overwrite_and_incomplete_replay(self):
        project = self.root / "project"
        project.mkdir()
        (project / "lean-toolchain").write_bytes((ROOT / "templates/lean-project/lean-toolchain").read_bytes())
        (project / "lakefile.toml").write_text('name = "local"\nsrcDir = "src"\n[leanOptions]\nautoImplicit = false\n'
                                               '[[lean_lib]]\nname = "Cards"\nroots = ["Research"]\nsrcDir = "cards"\n')
        project_flags = ["--project", str(project)]
        w = claw(4)
        self.verify("graph-edge-hypomorphic", w, *project_flags)
        dest = project / "src/cards/Research/CertCheck.lean"
        source = dest.read_bytes()
        for flags in ([], ["--module", "ResearchOther.CertCheck"], ["--module", "Cards.CertCheck"]):
            rc, error = cli_json("cert", "verify", "--kind", "graph-edge-hypomorphic", "--witness", str(self.witness),
                                 *project_flags, *flags)
            self.assertEqual(rc, 2, error)
            self.assertEqual(dest.read_bytes(), source)
        with mock_replay({"Research.CertCheck": {"rc": 127}}):
            result = self.verify("rational-ineq", inequality(), *project_flags, "--force", verdict="INCOMPLETE")
            self.assertEqual(result["checks"][-1]["reason"], "tool_unavailable")
        self.assertNotEqual(dest.read_bytes(), source)

    def test_lean_lakefile_uses_declared_roots(self):
        project = self.root / "layout"
        project.mkdir()
        (project / "lean-toolchain").write_bytes((ROOT / "templates/lean-project/lean-toolchain").read_bytes())
        (project / "lakefile.lean").write_text('import Lake\nopen Lake DSL\npackage examplePkg where\n'
                                               '  buildDir := "out"\n  leanLibDir := "oleans"\n'
                                               '-- lean_lib Ghost\nlean_lib Cards where\n'
                                               '  roots := #[`Research]\n  srcDir := "cards"\n')
        self.witness.write_text(json.dumps(cube()))
        rc, result = cli_json("cert", "verify", "--kind", "graph-iso", "--witness", str(self.witness),
                              "--project", str(project), "--module", "Ghost.Hidden")
        self.assertEqual(rc, 2, result)
        self.assertFalse((project / "Ghost/Hidden.lean").exists())
        self.verify("graph-iso", cube(), "--project", str(project))
        self.assertTrue((project / "cards/Research/CertCheck.lean").exists())
        self.assertTrue((project / "out/oleans/Research/CertCheck.olean").is_file())

    def test_search_replay_minimal_refutation_and_kernel_certificate(self):
        ws = self.root / ".math-research"
        ws.mkdir()
        env = dict(os.environ, PYTHONPATH=str(ROOT / "src"), QED_HOME=str(self.root / "qed-home"),
                   PYTHONDONTWRITEBYTECODE="1")

        def command(*args, code=0):
            proc = subprocess.run([sys.executable, "-m", "qed", *args, "--json"], cwd=ws, env=env,
                                  capture_output=True, text=True, timeout=60)
            self.assertEqual(proc.returncode, code, proc.stderr + proc.stdout)
            return json.loads(proc.stdout)

        search = str(ROOT / "tests/fixtures/cert/search_decks.py")
        log = command("falsify", search, "--script-arg", "4", "--label", "edge-recon-n4", code=1)["logged_to"]
        self.assertEqual(command("falsify", "--rerun", log)["status"], "reproduced")
        small = command("falsify", search, "--script-arg", "smaller", "--label", "edge-recon-smaller")
        self.assertTrue(small["reproducibility"]["exhaustive"])
        self.assertEqual(small["checked"], 12)
        command("conjecture", "add", "--id", "dense", "--statement", "Every sufficiently dense graph is edge-reconstructible")
        command("conjecture", "add", "--id", "all", "--parent", "dense", "--change", "drop density",
                "--statement", "Every finite simple graph is edge-reconstructible")
        command("conjecture", "refute", "--id", "all", "--evidence", log, "--minimal", "--minimal-evidence", small["logged_to"])
        accepted = command("cert", "verify", "--kind", "graph-edge-hypomorphic", "--witness", log, "--from-falsify-index", "0")
        self.assertEqual(accepted["verdict"], "ACCEPTED")
        altered = json.loads(Path(log).read_bytes())["counterexamples"][0]["witness"]
        perm = altered["edge_matches"][0]["perm"]
        perm[0] = perm[1]
        self.verify("graph-edge-hypomorphic", altered, verdict="REJECTED")
