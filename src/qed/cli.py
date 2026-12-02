"""Command-line entry point. Subcommands are imported lazily to keep startup fast."""

from __future__ import annotations

import argparse
import importlib

from . import __version__
from .harnesses import HARNESSES

# name -> (module, function, help)
COMMANDS = {
    "setup": ("setup_cmd", "cmd_setup", "register skills with coding agents and bootstrap Lean/Mathlib/Python/LaTeX"),
    "uninstall": ("setup_cmd", "cmd_uninstall", "remove QED tools and installed skills"),
    "cache": ("cache_cmd", "cmd_cache", "download or inspect the shared Mathlib cache"),
    "doctor": ("doctor", "cmd_doctor", "verify the local toolchain end to end"),
    "init": ("workspace", "cmd_init", "create a .math-research/ workspace with a Lean project"),
    "link": ("workspace", "cmd_link", "give an existing Lake project the shared Mathlib of the QED base project"),
    "lock": ("audit", "cmd_lock", "lock the statement of a target theorem"),
    "audit": ("audit", "cmd_audit", "zero-cheating audit of a Lean project"),
    "cert": ("cert", "cmd_cert", "emit and audit Lean 4 witness certificates from computational evidence"),
    "conjecture": ("conjecture", "cmd_conjecture", "track conjecture variants, refutations, literature baselines and lock promotion"),
    "ledger": ("workspace", "cmd_ledger", "add audited lemmas to the verified ledger / re-verify it"),
    "falsify": ("falsify", "cmd_falsify", "search for counterexamples with Python/SymPy/NumPy"),
    "search": ("search", "cmd_search", "search Mathlib declarations (local index, #check, Loogle)"),
    "lit": ("lit", "cmd_lit", "look up arXiv metadata, abstracts and source excerpts"),
    "paper": ("paper", "cmd_paper", "build an arXiv-style LaTeX paper from verified artifacts"),
}


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="qed", description="QED: local harness for machine-checked mathematical research.",
                                epilog="Quick start: npx qed-agents setup   (or qed doctor)")
    p.add_argument("--version", action="version", version=f"qed {__version__}")
    sub = p.add_subparsers(dest="command", metavar="<command>")

    s = sub.add_parser("setup", help=COMMANDS["setup"][2])
    s.add_argument("--dry-run", action="store_true", help="show what would be done without changing anything")
    agent_help = "auto | all | none | comma list of: " + ",".join(HARNESSES)
    s.add_argument("-y", "--yes", action="store_true", help="accept defaults without interactive prompts")
    group = s.add_mutually_exclusive_group()
    group.add_argument("--add-path", dest="add_path", action="store_true", default=None, help="update your shell profile")
    group.add_argument("--no-add-path", dest="add_path", action="store_false", help="leave your shell profile alone")
    s.add_argument("--agents", default=None, help=agent_help + " (default: auto)")
    s.add_argument("--profile", choices=("quick", "full"), help="Mathlib cache scope (default: quick, Mathlib.Tactic)")
    s.add_argument("--force", action="store_true", help="allow replacement of a newer installed runtime")
    s.add_argument("--skip", help="comma list of steps to skip: agents,cli,lean,python,latex,doctor")
    s.add_argument("--mathlib-modules", help="only fetch cache for these Mathlib modules and their imports (saves disk)")
    s.add_argument("--json", action="store_true")

    s = sub.add_parser("uninstall", help=COMMANDS["uninstall"][2])
    s.add_argument("--agents", default="all", help=agent_help + " (default: all)")
    s.add_argument("--dry-run", action="store_true")
    s.add_argument("--purge", action="store_true", help="also remove backups and the managed Lean base")
    s.add_argument("--json", action="store_true")

    cache = sub.add_parser("cache", help=COMMANDS["cache"][2]).add_subparsers(dest="action", required=True)
    s = cache.add_parser("get", help="download precompiled modules")
    s.add_argument("modules", nargs="*")
    s.add_argument("--all", action="store_true", help="download the full Mathlib cache")
    s.add_argument("--json", action="store_true")
    cache.add_parser("status", help="show cache scope and size").add_argument("--json", action="store_true")

    s = sub.add_parser("doctor", help=COMMANDS["doctor"][2])
    s.add_argument("--quick", action="store_true", help="skip the Mathlib smoke build")
    s.add_argument("--json", action="store_true")

    s = sub.add_parser("init", help=COMMANDS["init"][2])
    s.add_argument("dir", nargs="?", default=".", help="directory that will contain .math-research/")
    s.add_argument("--problem", help="problem statement text")
    s.add_argument("--problem-file", help="file containing the problem statement")
    s.add_argument("--json", action="store_true")

    s = sub.add_parser("link", help=COMMANDS["link"][2])
    s.add_argument("project", nargs="?", default=".", help="Lake project directory (e.g. a checked-out example)")

    for name in ("lock", "audit"):
        s = sub.add_parser(name, help=COMMANDS[name][2])
        s.add_argument("--project", help="Lake project directory (default: nearest lakefile or .math-research/lean)")
        s.add_argument("--theorem", "-t", action="append", default=[], help="fully qualified theorem name (repeatable)")
        s.add_argument("--timeout", type=int, default=1800, help="build timeout in seconds")
        s.add_argument("--json", action="store_true")
        if name == "lock":
            s.add_argument("--force", action="store_true", help="overwrite an existing lock for the same theorem")
            s.add_argument("--migrate", action="store_true", help="verify and upgrade existing locks (default: all locked targets)")
        else:
            s.add_argument("--no-lock", action="store_true", help="skip statement-integrity (for ledger lemmas with no locked statement)")
            s.add_argument("--targets-only", action="store_true",
                           help="judge only the targets; unfinished or axiomatic declarations they do not depend on are ignored")
            s.add_argument("--report-dir", help="write audit.json and audit.md here")
            s.add_argument("--no-clean", action="store_true", help="reuse existing build outputs (faster, weaker)")

    cert = sub.add_parser("cert", help=COMMANDS["cert"][2]).add_subparsers(dest="action", required=True)
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--kind", required=True,
                        choices=("graph-iso", "graph-non-iso", "graph-edge-hypomorphic", "rational-ineq"))
    common.add_argument("--witness", required=True, help="witness JSON or a falsify log")
    common.add_argument("--from-falsify-index", type=int, metavar="N", help="use counterexamples[N] from the log")
    common.add_argument("--namespace", default="Research")
    common.add_argument("--prefix", default="cert")
    common.add_argument("--json", action="store_true")
    s = cert.add_parser("emit", parents=[common], help="write the certificate as a standalone Lean module")
    s.add_argument("--out", required=True, help="output .lean file")
    s = cert.add_parser("verify", parents=[common], help="emit the module and run the kernel audit")
    s.add_argument("--project", help="existing Lake project (default: temporary, dependency-free project)")
    s.add_argument("--module", help="Lean module name (default: CertCheck, or Research.CertCheck in a project)")
    s.add_argument("--force", action="store_true", help="replace an existing certificate module")
    s.add_argument("--report-dir", help="write audit.json and audit.md here")
    s.add_argument("--timeout", type=int, default=300, help="audit timeout in seconds")

    conjecture = sub.add_parser("conjecture", help=COMMANDS["conjecture"][2]).add_subparsers(dest="action", required=True)
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--workspace", help="path to .math-research (default: discovered from cwd)")
    common.add_argument("--json", action="store_true")
    variant = argparse.ArgumentParser(add_help=False, parents=[common])
    variant.add_argument("--id", required=True, help="conjecture ID")

    s = conjecture.add_parser("add", parents=[variant], help="record a conjecture or a change to its hypotheses")
    s.add_argument("--statement", required=True)
    s.add_argument("--parent")
    s.add_argument("--change", default="")
    s.add_argument("--quantifiers", default="")
    s.add_argument("--domain", default="")
    s.add_argument("--note", default="")

    s = conjecture.add_parser("refute", parents=[variant], help="record a counterexample from a falsify log")
    s.add_argument("--evidence", required=True, metavar="LOG")
    s.add_argument("--minimal", action="store_true", help="claim minimality over the supplied smaller scopes")
    s.add_argument("--minimal-evidence", action="append", default=[], metavar="LOG",
                   help="exhaustive smaller-scope falsify log (repeatable)")
    s.add_argument("--witness-summary", default="")
    s.add_argument("--exclude", action="store_true", help="also exclude this claim in the verified ledger")

    states = ("open", "testing", "parked")
    s = conjecture.add_parser("status", parents=[variant], help="update an unresolved conjecture")
    s.add_argument("--state", choices=states, required=True)
    s.add_argument("--note")
    s = conjecture.add_parser("promote", parents=[variant], help="link a variant to a locked Lean theorem")
    s.add_argument("--theorem", "-t", required=True)
    s.add_argument("--project", help="Lake project directory (default: workspace lean/)")

    s = conjecture.add_parser("baseline", parents=[common], help="compare variants to a published theorem")
    s.add_argument("--id", help="baseline ID (default: next B number)")
    s.add_argument("--ref", required=True)
    s.add_argument("--theorem-label", required=True)
    s.add_argument("--hypotheses", required=True)
    s.add_argument("--diff", default="")
    s.add_argument("--conjecture", action="append", default=[], help="linked conjecture ID (repeatable)")
    s.add_argument("--expert-check", action="append", default=[], help="question for expert review (repeatable)")
    s.add_argument("--note", default="")
    s = conjecture.add_parser("list", parents=[common], help="show variants and literature baselines")
    s.add_argument("--status", choices=(*states, "refuted", "promoted"))

    s = sub.add_parser("ledger", help=COMMANDS["ledger"][2])
    s.add_argument("action", choices=["add", "exclude", "verify", "list"])
    s.add_argument("--claim", help="exclude: the false claim, in one line")
    s.add_argument("--evidence", help="exclude: the falsify log (falsify/NNN-*.json) containing the counterexample")
    s.add_argument("--theorem", "-t", action="append", default=[])
    s.add_argument("--note", default="", help="one-line informal description for the ledger entry")
    s.add_argument("--workspace", help="path to .math-research (default: discovered from cwd)")
    s.add_argument("--json", action="store_true")

    s = sub.add_parser("falsify", help=COMMANDS["falsify"][2])
    s.add_argument("script", nargs="?", help="Python script to run in the QED environment")
    s.add_argument("--forall", action="append", default=[], metavar="VAR=ITERABLE",
                   help="quantified variable, e.g. n=range(1,200) (repeatable; later ones may depend on earlier ones)")
    s.add_argument("--where", help="precondition (Python expression); cases where it is false are skipped")
    s.add_argument("--claim", help="claim to test (Python expression that should be True)")
    s.add_argument("--setup", dest="setup_code", help="Python statements executed first (imports, helper defs)")
    s.add_argument("--max-counterexamples", type=int, default=5)
    s.add_argument("--timeout", type=int, default=120)
    s.add_argument("--label", help="short label; when a workspace exists the result is logged under falsify/")
    s.add_argument("--seed", type=int, help="experiment RNG seed")
    s.add_argument("--scope", help="description of the tested domain")
    s.add_argument("--script-arg", action="append", default=[], metavar="ARG", help="forward an argument to the script")
    s.add_argument("--input", action="append", default=[], metavar="PATH", help="freeze an input file for replay")
    s.add_argument("--bundle-dir", metavar="DIR", help="save a portable experiment bundle here")
    s.add_argument("--rerun", metavar="LOG", help="verify and replay a frozen log or bundle")
    s.add_argument("--backends", action="store_true", help="show available math packages and tools")
    s.add_argument("--json", action="store_true")

    s = sub.add_parser("search", help=COMMANDS["search"][2])
    s.add_argument("query", nargs="*", help="keywords (local index) or a Loogle query with --loogle")
    s.add_argument("--check", nargs="+", action="extend", default=[], metavar="NAME", help="ask Lean itself: do these names exist, and with what exact type?")
    s.add_argument("--loogle", action="store_true", help="query loogle.lean-lang.org (type patterns, e.g. '_ * (_ + _)')")
    s.add_argument("--limit", type=int, default=15)
    s.add_argument("--reindex", action="store_true")
    s.add_argument("--json", action="store_true")

    s = sub.add_parser("lit", help=COMMANDS["lit"][2])
    s.add_argument("query", nargs="*", help="keywords")
    s.add_argument("--id", dest="arxiv_id", help="arXiv identifier, e.g. 2609.40324")
    s.add_argument("--source", action="store_true", help="with --id: download the LaTeX source")
    s.add_argument("--grep", help="with --source: only print lines matching this regex (with context)")
    s.add_argument("--limit", type=int, default=8)
    s.add_argument("--json", action="store_true")

    s = sub.add_parser("paper", help=COMMANDS["paper"][2])
    s.add_argument("action", choices=["init", "build"])
    s.add_argument("--workspace", help="path to .math-research (default: discovered from cwd)")
    s.add_argument("--out", help="output directory (default: <workspace>/paper)")
    s.add_argument("--no-audit", action="store_true", help="build: reuse the existing audit report instead of re-auditing")
    s.add_argument("--json", action="store_true")
    return p


def main(argv=None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if not args.command:
        parser.print_help()
        return 0
    module, func, _ = COMMANDS[args.command]
    try:
        return int(getattr(importlib.import_module(f".{module}", __package__), func)(args) or 0)
    except (KeyboardInterrupt, EOFError):
        return 130
