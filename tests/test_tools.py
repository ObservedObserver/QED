"""Tests for the pieces that do not need Lean: lexer, falsify, setup planning, workspace layout."""

import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from helpers import ROOT, LeanCase, FIXTURE, cli_json, mock_replay  # noqa: F401
from qed import lexer

QED = [sys.executable, "-m", "qed"]


def qed(*args, env=None, cwd=None):
    e = dict(os.environ, PYTHONPATH=str(ROOT / "src"), PYTHONDONTWRITEBYTECODE="1", **(env or {}))
    p = subprocess.run([*QED, *args], capture_output=True, text=True, env=e, cwd=cwd)
    return p.returncode, p.stdout, p.stderr


class Lexer(unittest.TestCase):
    def rules(self, src):
        return [(f["rule"], f["line"]) for f in lexer.scan(src) if f["severity"] == "error"]

    def test_finds_real_occurrences_only(self):
        src = ("-- sorry\n/- axiom foo /- sorry -/ still comment sorry -/\n"
               "def s := \"sorry\"\ntheorem a : True := by\n  sorry\n"
               "theorem h_sorry' : True := trivial\ntheorem b : sorry_free = sorry_free := rfl\n"
               "axiom bad : False\nlemma c : True := by native_decide\n")
        self.assertEqual(self.rules(src), [("sorry", 5), ("axiom", 8), ("native_decide", 9)])

    def test_string_with_escaped_quote(self):
        self.assertEqual(self.rules('def s := "a \\" sorry"\ndef t := 1\n'), [])

    def test_identifiers_containing_keywords_are_not_flagged(self):
        self.assertEqual(self.rules("theorem axiom_of_choice' : True := trivial\ndef x := Foo.sorry.bar\n"), [])

    def test_combined_extern_attribute_and_eol_axiom_are_flagged(self):
        src = '@[inline, extern "c_fn"] opaque f : Nat\naxiom\n  bad : False\n'
        self.assertEqual(self.rules(src), [("implemented_by", 1), ("axiom", 2)])


class Falsify(unittest.TestCase):
    def test_carriage_return_before_counterexample(self):
        with tempfile.TemporaryDirectory() as d:
            script = Path(d) / "check.py"
            script.write_text("print('checked 2 cases\\rCOUNTEREXAMPLE n=2')\n")
            rc, out, err = qed("falsify", str(script), "--json")
        self.assertEqual(rc, 1, err)
        self.assertEqual(json.loads(out)["verdict"], "counterexample_found")

    def test_finds_counterexample(self):
        rc, out, _ = qed("falsify", "--forall", "n=range(1,30)", "--claim", "2*factorial(n) < n**n", "--json")
        r = json.loads(out)
        self.assertEqual(rc, 1)
        self.assertEqual(r["verdict"], "counterexample_found")
        self.assertEqual(r["counterexamples"][0], {"n": 1})

    def test_true_claim_reports_coverage_not_proof(self):
        rc, out, _ = qed("falsify", "--forall", "n=range(3,60)", "--claim", "2*factorial(n) < n**n", "--json")
        r = json.loads(out)
        self.assertEqual((rc, r["verdict"], r["checked"]), (0, "no_counterexample", 57))
        self.assertIn("not a proof", r["note"])

    def test_dependent_domains_and_precondition(self):
        rc, out, _ = qed("falsify", "--forall", "n=range(0,25)", "--forall", "k=range(0,n+1)", "--where", "k % 2 == 0",
                         "--claim", "comb(n,k) == comb(n,n-k)", "--json")
        r = json.loads(out)
        self.assertEqual(r["verdict"], "no_counterexample")
        self.assertEqual(r["checked"], 169)
        self.assertEqual(r["checked"] + r["skipped"], 325)

    def test_domain_error_is_undefined_not_counterexample(self):
        rc, out, _ = qed("falsify", "--forall", "n=range(0,3)", "--claim", "1/n > 0", "--json")
        r = json.loads(out)
        self.assertEqual((rc, r["verdict"], r["checked"], r["exhausted"]), (2, "undefined", 3, True))
        self.assertEqual(r["counterexamples"], [])
        self.assertEqual(r["errors"], [])
        self.assertEqual(len(r["undefined"]), 1)
        self.assertEqual(r["undefined"][0]["n"], 0)
        self.assertIn("ZeroDivisionError", r["undefined"][0]["_error"])

    def test_domain_error_does_not_hide_later_real_counterexample(self):
        rc, out, _ = qed("falsify", "--forall", "n=range(0,4)", "--claim", "1/n > 1", "--json")
        r = json.loads(out)
        self.assertEqual((rc, r["verdict"]), (1, "counterexample_found"))
        self.assertEqual(r["counterexamples"], [{"n": 1}, {"n": 2}, {"n": 3}])
        self.assertEqual(r["undefined"][0]["n"], 0)

    def test_programming_error_aborts_as_error_not_counterexample(self):
        rc, out, _ = qed("falsify", "--forall", "n=range(0,10)", "--claim", "sq(n) >= 0", "--json")
        r = json.loads(out)
        self.assertEqual((rc, r["verdict"], r["checked"], r["exhausted"]), (2, "error", 1, False))
        self.assertEqual(r["counterexamples"], [])
        self.assertEqual(r["undefined"], [])
        self.assertEqual(len(r["errors"]), 1)
        self.assertEqual(r["errors"][0]["input"], {"n": 0})
        self.assertIn("NameError", r["errors"][0]["error"])

    def test_custom_script_error_entries_are_undefined(self):
        with tempfile.TemporaryDirectory() as d:
            script = Path(d) / "legacy.py"
            script.write_text("from qed_falsify import report\nreport(1, [{'n': 0, '_error': 'old error'}])\n")
            rc, out, _ = qed("falsify", str(script), "--json")
            r = json.loads(out)
            self.assertEqual((rc, r["verdict"], r["counterexamples"]), (2, "undefined", []))
            self.assertEqual(r["undefined"], [{"n": 0, "_error": "old error"}])

    def test_script_mode_and_timeout(self):
        with tempfile.TemporaryDirectory() as d:
            s = Path(d) / "s.py"
            s.write_text("from qed_falsify import report\nreport(checked=10, counterexamples=[{'x': 3}])\n")
            rc, out, _ = qed("falsify", str(s), "--json")
            self.assertEqual(json.loads(out)["verdict"], "counterexample_found")
            s.write_text("while True: pass\n")
            rc, out, _ = qed("falsify", str(s), "--timeout", "2", "--json")
            self.assertEqual((rc, json.loads(out)["verdict"]), (2, "timeout"))
            s.write_text("raise SystemExit(3)\n")
            rc, out, _ = qed("falsify", str(s), "--json")
            self.assertEqual(json.loads(out)["verdict"], "error")


class LedgerExclusion(unittest.TestCase):
    def test_only_clean_falsify_evidence_can_exclude_a_claim(self):
        with tempfile.TemporaryDirectory() as d:
            ws = Path(d) / ".math-research"
            ws.mkdir()
            md, ledger = ws / "verified_ledger.md", ws / "verified_ledger.json"
            cases = [("n * n < 10", 10, "counterexample_found", 1),
                     ("sq(n) >= 0", 10, "error", 2), ("1/n > 0", 3, "undefined", 2)]
            for claim, limit, verdict, code in cases:
                with self.subTest(claim=claim):
                    rc, out, err = qed("falsify", "--forall", f"n=range({limit})", "--claim", claim,
                                       "--label", verdict, "--json", cwd=ws)
                    self.assertEqual(rc, code, out + err)
                    result = json.loads(out)
                    log = Path(result.pop("logged_to"))
                    self.assertEqual(json.loads(log.read_text()), result)
                    self.assertEqual(result["verdict"], verdict)
                    if verdict != "counterexample_found":
                        original = (md.read_bytes(), ledger.read_bytes())
                    rc, out, err = qed("ledger", "exclude", "--claim", claim, "--evidence", str(log), cwd=ws)
                    if verdict == "counterexample_found":
                        self.assertEqual(rc, 0, out + err)
                        self.assertIn("**False:** " + claim, md.read_text())
                        self.assertEqual(json.loads(ledger.read_text())["excluded"][0]["counterexample"], {"n": 4})
                    else:
                        self.assertEqual(rc, 1, out + err)
                        self.assertIn("REFUSED:", out)
                        self.assertEqual((md.read_bytes(), ledger.read_bytes()), original)

    def test_legacy_logs_must_have_a_clean_witness_and_no_errors(self):
        with tempfile.TemporaryDirectory() as d:
            ws = Path(d) / ".math-research"
            ws.mkdir()
            log = ws / "legacy.json"
            bad = {"n": 0, "_error": "NameError: missing helper"}
            for witnesses, errors in [([bad], []), ([{"n": 2}], [{"error": "NameError"}])]:
                log.write_text(json.dumps({"verdict": "counterexample_found", "counterexamples": witnesses,
                                           "errors": errors}))
                rc, out, _ = qed("ledger", "exclude", "--claim", "claim", "--evidence", str(log), cwd=ws)
                self.assertEqual(rc, 1)
                self.assertIn("REFUSED:", out)
                self.assertFalse((ws / "verified_ledger.json").exists())
                self.assertFalse((ws / "verified_ledger.md").exists())
            log.write_text(json.dumps({"verdict": "counterexample_found", "counterexamples": [bad, {"n": 2}]}))
            rc, out, _ = qed("ledger", "exclude", "--claim", "claim", "--evidence", str(log), "--json", cwd=ws)
            self.assertEqual(rc, 0, out)
            self.assertEqual(json.loads(out)["excluded"]["counterexample"], {"n": 2})


class Ledger(LeanCase):
    """Only audited lemmas can enter the ledger."""

    def workspace(self, main_text=None) -> Path:
        ws = Path(tempfile.mkdtemp(prefix="ws-", dir=self.tmp)) / ".math-research"
        ws.mkdir()
        files = {"Fixture/Main.lean": main_text} if main_text else None
        self.project(files).rename(ws / "lean")
        return ws

    def test_incomplete_audit_blocks_admission_and_verification(self):
        ws = self.workspace()
        args = ("--workspace", str(ws))
        rc, _ = cli_json("ledger", "add", "-t", "Fixture.main", *args)
        self.assertEqual(rc, 0)
        original = (ws / "verified_ledger.json").read_bytes()
        with mock_replay({"Fixture.Main": {"rc": 127}}):
            rc, report = cli_json("ledger", "add", "-t", "Fixture.sumTo_succ", *args)
            self.assertNotEqual(rc, 0)
            self.assertEqual(report["verdict"], "INCOMPLETE")
            rc, result = cli_json("ledger", "verify", *args)
            self.assertNotEqual(rc, 0)
            self.assertFalse(result["ok"])
            self.assertEqual(result["audit"]["verdict"], "INCOMPLETE")
            self.assertEqual(result["changed_statements"], [])
        self.assertEqual((ws / "verified_ledger.json").read_bytes(), original)

    def test_verified_lemma_is_added_and_unverified_refused(self):
        from helpers import main_file
        pre = "theorem shaky (n : Nat) : sumTo n ≤ n * n := by sorry\n\n"
        ws = self.workspace()
        (ws / "lean" / "Fixture" / "Draft.lean").write_text("import Fixture.Defs\nnamespace Fixture\n" + pre + "end Fixture\n")
        rc, out, err = qed("ledger", "add", "-t", "Fixture.sumTo_succ", "--note", "unfolding step", "--workspace", str(ws), "--json")
        self.assertEqual(rc, 0, out + err)
        entry = json.loads(out)["added"][0]
        self.assertEqual(entry["theorem"], "Fixture.sumTo_succ")
        self.assertEqual(entry["fingerprint_version"], 2)
        self.assertNotIn("sorryAx", entry["axioms"])
        md = (ws / "verified_ledger.md").read_text()
        self.assertIn("Fixture.sumTo_succ", md)
        rc, out, _ = qed("ledger", "add", "-t", "Fixture.shaky", "--workspace", str(ws))
        self.assertEqual(rc, 1)
        self.assertIn("REFUSED", out)
        self.assertNotIn("shaky", (ws / "verified_ledger.md").read_text())
        rc, out, _ = qed("ledger", "verify", "--workspace", str(ws))
        self.assertEqual(rc, 0, out)
        # the lemma's statement silently changes after it was verified -> drift is detected
        main = ws / "lean" / "Fixture" / "Main.lean"
        main.write_text(main.read_text().replace("sumTo (n + 1) = (n + 1) + sumTo n := rfl", "sumTo (n + 1) = sumTo n + (n + 1) := Nat.add_comm _ _"))
        rc, out, _ = qed("ledger", "verify", "--workspace", str(ws))
        self.assertIn("LEDGER DRIFT", out)
        self.assertEqual(rc, 1)

    def test_exclusion_requires_a_counterexample_on_file(self):
        ws = self.workspace()
        (ws / "falsify").mkdir()
        good, bad = ws / "falsify" / "001-x.json", ws / "falsify" / "002-y.json"
        good.write_text(json.dumps({"verdict": "counterexample_found", "counterexamples": [{"n": 2}]}))
        bad.write_text(json.dumps({"verdict": "no_counterexample", "counterexamples": []}))
        rc, out, _ = qed("ledger", "exclude", "--claim", "n! < n^n / 2 for all n", "--evidence", "falsify/001-x.json",
                         "--workspace", str(ws), cwd=str(ws.parent))
        self.assertEqual(rc, 0, out)
        rc, out, _ = qed("ledger", "exclude", "--claim", "something true", "--evidence", str(bad), "--workspace", str(ws))
        self.assertEqual(rc, 1)
        md = (ws / "verified_ledger.md").read_text()
        self.assertIn("n! < n^n / 2", md)
        self.assertNotIn("something true", md)
        # exclusions survive later additions
        rc, out, err = qed("ledger", "add", "-t", "Fixture.sumTo_succ", "--workspace", str(ws))
        self.assertEqual(rc, 0, out + err)
        md = (ws / "verified_ledger.md").read_text()
        self.assertIn("n! < n^n / 2", md)
        self.assertIn("Fixture.sumTo_succ", md)

    def test_parallel_ledger_adds_do_not_race(self):
        """Two agents admitting lemmas at the same time: both must succeed and both entries must survive."""
        import subprocess, sys, os
        from helpers import ROOT, MAIN_HEADER, main_file
        pre = "theorem second (n : Nat) : n + 0 = n := rfl\n\n"
        ws = self.workspace(main_file(pre=pre))
        env = dict(os.environ, PYTHONPATH=str(ROOT / "src"), PYTHONDONTWRITEBYTECODE="1")
        procs = [subprocess.Popen([sys.executable, "-m", "qed", "ledger", "add", "-t", t, "--workspace", str(ws)],
                                  env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
                 for t in ("Fixture.sumTo_succ", "Fixture.second", "Fixture.main")]
        outs = [p.communicate() + (p.returncode,) for p in procs]
        self.assertEqual([o[2] for o in outs], [0, 0, 0], outs)
        names = {e["theorem"] for e in json.loads((ws / "verified_ledger.json").read_text())["entries"]}
        self.assertEqual(names, {"Fixture.sumTo_succ", "Fixture.second", "Fixture.main"})

    def test_ledger_add_is_scoped_and_preserves_unrelated_build_cache(self):
        """Admitting a lemma cleans and builds only its import closure, unaffected by unrelated drafts."""
        ws = self.workspace()
        lean = ws / "lean"
        (lean / "Fixture" / "Sibling.lean").write_text("namespace Fixture\ntheorem sibling : True := trivial\nend Fixture\n")
        # Pre-build Sibling so its .olean exists before calling ledger add on Main.
        build = subprocess.run(["lake", "build", "Fixture.Sibling"], cwd=str(lean), capture_output=True, text=True)
        self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
        sib_olean = lean / ".lake" / "build" / "lib" / "lean" / "Fixture" / "Sibling.olean"
        self.assertTrue(sib_olean.exists())
        sib_mtime = sib_olean.stat().st_mtime_ns
        # Add an unrelated broken draft file with a syntax error.
        (lean / "Fixture" / "BrokenDraft.lean").write_text("namespace Fixture\ntheorem broken :=\n")
        rc, out, err = qed("ledger", "add", "-t", "Fixture.sumTo_succ", "--workspace", str(ws), "--json")
        self.assertEqual(rc, 0, out + err)
        self.assertTrue(sib_olean.exists(), "scoped ledger add must not wipe unrelated .olean files")
        self.assertEqual(sib_olean.stat().st_mtime_ns, sib_mtime)
        # Still catches a custom axiom smuggled in through an imported dependency.
        (lean / "Fixture" / "Trust.lean").write_text("namespace Fixture\naxiom secret : False\nend Fixture\n")
        (lean / "Fixture" / "Cheater.lean").write_text(
            "import Fixture.Trust\nnamespace Fixture\ntheorem bogus : 1 = 2 := secret.elim\nend Fixture\n"
        )
        rc, out, _ = qed("ledger", "add", "-t", "Fixture.bogus", "--workspace", str(ws))
        self.assertEqual(rc, 1)
        self.assertIn("REFUSED", out)


class Link(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name) / "base"
        self.project = Path(tmp.name) / "project"
        self.project.mkdir()
        self.lakefile = self.project / "lakefile.toml"
        self.lakefile.write_text('name = "test"\n')
        self.shared = self.base / ".lake/packages"
        self.dst = self.project / ".lake/packages"
        self.base_tc = self.base / "lean-toolchain"
        self.tc = self.project / "lean-toolchain"
        self.base_manifest = self.base / "lake-manifest.json"
        self.manifest = self.project / "lake-manifest.json"
        self.env = {"QED_LEAN_BASE": str(self.base)}
        self.mathlib = {"name": "mathlib", "type": "git", "rev": "abc"}

    def populate(self):
        self.shared.mkdir(parents=True)
        self.base_tc.write_text("leanprover/lean4:v4.20.0\n")
        self.tc.write_text(self.base_tc.read_text().strip())
        self.base_manifest.write_text(json.dumps({"packages": [self.mathlib, {"name": "extra", "rev": "def"}]}))
        self.manifest.write_text(json.dumps({"packages": [self.mathlib]}, indent=4) + "\n")

    def snapshot(self):
        files = {}
        for path in self.project.rglob("*"):
            if path.is_symlink():
                value = ("link", os.readlink(path))
            else:
                value = path.read_bytes() if path.is_file() else None
            files[path.relative_to(self.project)] = value
        return files

    def assertRefused(self, message):
        before = self.snapshot()
        rc, out, err = qed("link", str(self.project), env=self.env)
        self.assertEqual(rc, 1, out + err)
        self.assertIn(message, out)
        self.assertEqual(self.snapshot(), before)

    def test_missing_cache(self):
        self.assertRefused("qed setup")

    def test_non_project(self):
        self.lakefile.unlink()
        rc, out, err = qed("link", str(self.project), env=self.env)
        self.assertEqual(rc, 2, out + err)

    def test_toolchain_mismatch(self):
        self.populate()
        self.tc.write_text("another-toolchain\n")
        self.assertRefused("toolchain mismatch")

    def test_manifest_mismatch_with_and_without_local_packages(self):
        self.populate()
        self.manifest.write_text(json.dumps({"packages": [dict(self.mathlib, rev="other")]}))
        self.assertRefused("mathlib")
        self.dst.mkdir(parents=True)
        self.assertRefused("mathlib")

    def test_manifest_requires_shared_package_and_matching_type(self):
        self.populate()
        for changes in ({"name": "missing"}, {"type": "path"}):
            with self.subTest(changes=changes):
                package = dict(self.mathlib, **changes)
                self.manifest.write_text(json.dumps({"packages": [package]}))
                self.assertRefused(package["name"])

    def test_missing_or_invalid_manifest(self):
        self.populate()
        self.base_manifest.unlink()
        self.assertRefused("lake-manifest.json")
        for text in ("{", '{"packages": {}}'):
            self.base_manifest.write_text(text)
            self.assertRefused("lake-manifest.json")
        self.base_manifest.write_text('{"packages": []}')
        self.manifest.write_text("null")
        self.assertRefused("lake-manifest.json")

    def test_conflicting_packages_directory(self):
        self.populate()
        self.dst.mkdir(parents=True)
        (self.dst / "local").write_text("local dependency")
        self.assertRefused("already exists locally")

    def test_conflicting_packages_symlink(self):
        self.populate()
        other = self.project.parent / "other"
        other.mkdir()
        self.dst.parent.mkdir()
        self.dst.symlink_to(other, target_is_directory=True)
        self.assertRefused(str(other))

    def test_compatible_link_preserves_metadata_and_is_idempotent(self):
        self.populate()
        manifest, tc = self.manifest.read_bytes(), self.tc.read_bytes()
        for message in ("linked", "already linked"):
            rc, out, err = qed("link", str(self.project), env=self.env)
            self.assertEqual(rc, 0, out + err)
            self.assertIn(message, out)
            self.assertTrue(self.dst.is_symlink())
            self.assertEqual(self.dst.resolve(), self.shared.resolve())
            self.assertEqual((self.manifest.read_bytes(), self.tc.read_bytes()), (manifest, tc))

    def test_link_fills_missing_metadata_on_first_link_and_relink(self):
        self.populate()
        for _ in range(2):
            self.manifest.unlink()
            self.tc.unlink()
            rc, out, err = qed("link", str(self.project), env=self.env)
            self.assertEqual(rc, 0, out + err)
            self.assertEqual(self.manifest.read_bytes(), self.base_manifest.read_bytes())
            self.assertEqual(self.tc.read_bytes(), self.base_tc.read_bytes())
            self.assertEqual(self.dst.resolve(), self.shared.resolve())

    def test_init_succeeds_before_setup(self):
        rc, out, err = qed("init", str(self.project), "--json", env=self.env)
        self.assertEqual(rc, 0, out + err)
        result = json.loads(out)
        self.assertTrue(result["ok"])
        self.assertFalse(result["packages_linked"])
        self.assertIn("qed setup", result["packages"])


class SourceBuildGuard(unittest.TestCase):
    """The audit must never make Lake clone or compile a dependency such as Mathlib."""

    def test_read_only_shared_dependency_cache(self):
        from qed import audit
        with tempfile.TemporaryDirectory() as d:
            project = Path(d) / "project"
            shared = Path(d) / "shared-packages"
            dep = shared / "fake-dep"
            (project / ".lake").mkdir(parents=True)
            (project / ".lake/packages").symlink_to(shared, target_is_directory=True)
            (dep / "FakeDep").mkdir(parents=True)
            (dep / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage fake\nlean_lib FakeDep\n")
            (dep / "FakeDep/Basic.lean").touch()
            (dep / "FakeDep/Missing.lean").touch()
            olean = dep / ".lake/build/lib/lean/FakeDep/Basic.olean"
            olean.parent.mkdir(parents=True)
            olean.write_bytes(b"cached")
            source = project / "Main.lean"
            entries = [shared, *shared.rglob("*")]
            for path in entries:
                path.chmod(0o555 if path.is_dir() else 0o444)

            def snapshot():
                return {p: (p.stat().st_mode, p.stat().st_ctime_ns, p.stat().st_mtime_ns)
                        for p in [shared, *shared.rglob("*")]}

            try:
                before = snapshot()
                with patch.object(audit, "run", side_effect=AssertionError("dependency lookup invoked Lake")):
                    source.write_text("import FakeDep.Basic\n")
                    self.assertEqual(audit.uncached_imports(project, {"Main": source}), [])
                    source.write_text("import FakeDep.Basic\nimport FakeDep.Missing\n")
                    missing = audit.uncached_imports(project, {"Main": source})
                self.assertEqual([(m["module"], m["category"]) for m in missing],
                                 [("FakeDep.Missing", "missing_import")])
                self.assertEqual(snapshot(), before)
            finally:
                for path in entries:
                    if path.is_dir():
                        path.chmod(0o755)

    def test_toml_layout_without_lake_or_tomllib(self):
        from qed import audit
        with tempfile.TemporaryDirectory() as d:
            pkg = Path(d)
            (pkg / "lakefile.toml").write_text(
                "srcDir = 'src'\nbuildDir=\"artifacts\" # custom layout\n"
                "leanLibDir = 'lib#lean'\nirDir = 'intermediate'\n"
                "[[require]]\nname = 'dep'\n[[lean_lib]] # custom roots\n"
                "name = 'Cards'\nsrcDir = 'cards'\nroots = [\n 'Research', # main\n \"Other\",\n]\n"
                "[[lean_lib]]\nname = 'More'\n")
            with patch.dict(sys.modules, tomllib=None), patch.object(audit, "run", side_effect=AssertionError):
                build = pkg / "artifacts"
                self.assertEqual(audit._artifact_dirs(pkg), (build, build / "lib#lean", build / "intermediate"))
                self.assertEqual(audit._dependency_lib_dir(pkg), build / "lib#lean")
                self.assertEqual(audit.lib_roots(pkg), [("Research", pkg / "src/cards"),
                                                        ("Other", pkg / "src/cards"), ("More", pkg / "src")])

    def make(self, d, with_packages: bool, cached: bool):
        import helpers
        p = Path(d) / "proj"
        (p / "P").mkdir(parents=True)
        (p / "lakefile.toml").write_text('name = "p"\n[[require]]\nname = "mathlib"\nscope = "leanprover-community"\n[[lean_lib]]\nname = "P"\n')
        (p / "P.lean").write_text("import Mathlib\nimport Mathlib.Tactic\ntheorem t : True := trivial\n")
        if with_packages:
            ml = p / ".lake/packages/mathlib"
            (ml / "Mathlib").mkdir(parents=True)
            (ml / "Mathlib.lean").write_text("")
            (ml / "Mathlib/Tactic.lean").write_text("")
            if cached:
                (ml / ".lake/build/lib/lean/Mathlib").mkdir(parents=True)
                (ml / ".lake/build/lib/lean/Mathlib/Tactic.olean").write_text("")
        return helpers.audit.audit_project(p, ["t"], use_lock=False, timeout=30)

    def test_missing_packages_are_not_cloned(self):
        with tempfile.TemporaryDirectory() as d:
            r = self.make(d, with_packages=False, cached=False)
            self.assertEqual(r["verdict"], "REJECTED")
            self.assertEqual(r["diagnostics"][0]["category"], "missing_import")
            self.assertIn("qed link", r["diagnostics"][0]["hint"])
            self.assertFalse((Path(d) / "proj/.lake/packages").exists())

    def test_uncached_module_is_refused_and_named(self):
        with tempfile.TemporaryDirectory() as d:
            r = self.make(d, with_packages=True, cached=True)
            self.assertEqual(r["verdict"], "REJECTED")
            self.assertEqual([x["module"] for x in r["diagnostics"]], ["Mathlib"])
            self.assertIn("cache", r["diagnostics"][0]["hint"])


class MemoryGuard(unittest.TestCase):
    def test_monitor_retries_a_nonblocking_read_and_normalizes_both_streams(self):
        from qed import proc
        read = os.read
        retried = False

        def read_once_unavailable(fd, size):
            nonlocal retried
            if not retried and not os.get_blocking(fd):
                retried = True
                raise BlockingIOError
            return read(fd, size)

        code = "import os; os.write(1, b'a\\r\\nb\\rc'); os.write(2, b'd\\re\\r\\nf')"
        with patch.object(os, "read", side_effect=read_once_unavailable):
            result = proc.run([sys.executable, "-c", code], on_output=lambda line: None)
        self.assertTrue(retried)
        self.assertEqual((result.rc, result.out, result.err), (0, "a\nb\nc", "d\ne\nf"))

    def test_pipe_close_error_preserves_completed_result(self):
        from qed import proc
        spawn = subprocess.Popen

        def spawn_with_close_error(*args, **kwargs):
            child = spawn(*args, **kwargs)
            close = child.stdout.close

            def fail_close():
                close()
                raise OSError("pipe close failed")

            child.stdout.close = fail_close
            return child

        with patch.object(subprocess, "Popen", side_effect=spawn_with_close_error):
            result = proc.run([sys.executable, "-c", "print('done')"], on_output=lambda line: None)
        self.assertEqual((result.rc, result.out), (0, "done\n"))

    @unittest.skipUnless(sys.platform == "darwin", "macOS libproc ABI")
    def test_darwin_group_rss_reads_current_group(self):
        from qed import proc
        self.assertGreater(proc._darwin_group_rss(os.getpgrp()), 0)

    def test_topo_order_places_dependencies_before_dependents(self):
        from qed import audit
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)
            (p / "A.lean").write_text("import Mathlib.Tactic\n")
            (p / "B.lean").write_text("import A\n")
            (p / "C.lean").write_text("public import B\nprivate import A\n")
            order = audit._topo_order({"C": p / "C.lean", "A": p / "A.lean", "B": p / "B.lean"})
            self.assertEqual(order, ["A", "B", "C"])

    def test_default_build_jobs_honors_env_override(self):
        from qed import proc
        old = os.environ.get("QED_MAX_JOBS")
        try:
            os.environ["QED_MAX_JOBS"] = "1"
            self.assertEqual(proc.default_build_jobs(), 1)
            os.environ["QED_MAX_JOBS"] = "0"
            self.assertEqual(proc.default_build_jobs(), 0)
        finally:
            if old is None:
                os.environ.pop("QED_MAX_JOBS", None)
            else:
                os.environ["QED_MAX_JOBS"] = old

    def test_memory_and_job_limits_always_bounded_on_large_hosts(self):
        from qed import proc
        saved = {k: os.environ.pop(k, None) for k in ("QED_MAX_JOBS", "QED_LEAN_MEMORY_MB", "QED_MAX_RSS_MB")}
        try:
            for ram in (None, 7, 8, 16, 24, 32, 48, 64, 128, 256):
                jobs = proc.default_build_jobs(ram)
                per = proc.lean_memory_mb(ram)
                rss = proc.default_rss_budget_mb(ram)
                self.assertGreaterEqual(jobs, 1)
                self.assertLessEqual(jobs, 4)
                self.assertIsNotNone(per)
                self.assertGreaterEqual(per, 2048)
                self.assertLessEqual(per, 10240)
                self.assertIsNotNone(rss)
                if ram and ram >= 16:
                    self.assertLessEqual(rss, int(ram * 1024 * 0.45))
            self.assertEqual(proc.lean_memory_mb(7), 4096)
            self.assertEqual(proc.lean_memory_mb(16), 5120)
            self.assertEqual(proc.single_lean_rss_budget_mb(7), 4096)
            self.assertEqual(proc.single_lean_rss_budget_mb(16), 6144)
            self.assertEqual(proc.single_lean_rss_budget_mb(64), 9216)
        finally:
            for k, v in saved.items():
                if v is not None:
                    os.environ[k] = v

    def test_single_lean_rss_budget_honors_env_override(self):
        from qed import proc
        for mem in ("", "4096"):
            for rss, expected in (("9000", 9000), ("off", None)):
                with self.subTest(mem=mem, rss=rss), patch.dict(
                    os.environ, QED_LEAN_MEMORY_MB=mem, QED_MAX_RSS_MB=rss
                ):
                    self.assertEqual(proc.single_lean_rss_budget_mb(), expected)

    def test_rss_watchdog_kills_runaway_process(self):
        from qed import diagnose, proc
        r = proc.run(
            [sys.executable, "-c", "import time; b = bytearray(b'x') * (90 * 1024 * 1024); time.sleep(5)"],
            timeout=10, max_rss_mb=32, poll_interval=0.1,
        )
        self.assertFalse(r.ok)
        self.assertTrue(r.memory_exceeded, r.text)
        self.assertFalse(r.timed_out)
        self.assertGreater(r.peak_rss_mb, 32)
        diags = diagnose.parse(r.text, r.timed_out, r.memory_exceeded)
        self.assertTrue(any(d["category"] == "timeout" and "memory" in d["message"].lower() for d in diags), diags)

    def test_diagnose_recognizes_lean_memory_exception(self):
        from qed import diagnose
        msg = "libc++abi: terminating due to uncaught exception of type lean::memory_exception: excessive memory consumption detected at 'interpreter'"
        diags = diagnose.parse(msg)
        self.assertEqual(len(diags), 1)
        self.assertEqual(diags[0]["category"], "timeout")

    def test_init_writes_more_lean_args_memory_cap(self):
        with tempfile.TemporaryDirectory() as d:
            rc, out, err = qed("init", d, "--problem", "test", "--json")
            self.assertEqual(rc, 0, out + err)
            lf = (Path(d) / ".math-research" / "lean" / "lakefile.toml").read_text()
            self.assertRegex(lf, r'moreLeanArgs\s*=\s*\["-M\d+"\]')


if __name__ == "__main__":
    unittest.main()
