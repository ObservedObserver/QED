"""Portable experiment bundles, mathematical replay, and integrity checks."""

import copy
import hashlib
import json
import os
import random
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

from helpers import ROOT
from qed import backends, falsify_bundle
from qed.falsify import _check_float_soundness
from qed.pylib import qed_falsify as helper


class FalsifyBundles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.script = self.root / "experiment.py"
        self.bundle = self.root / "out"
        self.env = dict(os.environ, PYTHONPATH=str(ROOT / "src"), PYTHONDONTWRITEBYTECODE="1",
                        QED_HOME=str(self.root / "qed-home"))

    def cli(self, *args, code=0, cwd=None):
        proc = subprocess.run([sys.executable, "-m", "qed", "falsify", *map(str, args), "--json"],
                              cwd=cwd or self.root, env=self.env, capture_output=True, text=True)
        self.assertEqual(proc.returncode, code, proc.stdout + proc.stderr)
        return json.loads(proc.stdout)

    def save(self, *args, code=0):
        return self.cli(self.script, "--bundle-dir", self.bundle, *args, code=code)

    def reproduced(self, ref, **kwargs):
        result = self.cli("--rerun", ref, **kwargs)
        self.assertEqual((result["ok"], result["status"], result["matched"], result["integrity_ok"]),
                         (True, "reproduced", True, True))
        self.assertEqual(result["mismatches"], [])
        return result

    def saved_report(self, result):
        report = result.copy()
        log = Path(report.pop("logged_to"))
        self.assertEqual(json.loads(log.read_bytes()), report)
        return log

    def test_workspace_script_and_quick_snapshots(self):
        ws = self.root / ".math-research"
        ws.mkdir()
        source = b"import sys\r\nfrom pathlib import Path\r\nassert Path(__file__) == Path(sys.argv[0])\r\n"
        self.script.write_bytes(source)
        report = self.cli(self.script, "--label", "exp1", "--scope", "one case")
        log = self.saved_report(report)
        self.assertEqual(log, ws / "falsify/001-exp1.json")
        repro = report["reproducibility"]
        self.assertEqual(repro["snapshot_script"], "falsify/001-exp1.bundle/script.py")
        self.assertEqual((ws / repro["snapshot_script"]).read_bytes(), source)
        self.assertEqual(repro["script_sha256"], "sha256:" + hashlib.sha256(source).hexdigest())
        self.assertEqual(report["schema_version"], 2)
        self.assertEqual(repro["scope"], "one case")
        self.assertFalse(repro["exhaustive"])
        self.script.write_text("raise RuntimeError()")
        self.reproduced(log.relative_to(ws))
        self.reproduced(ws / repro["bundle_dir"])

        report = self.cli("--forall", "n=range(5)", "--where", "n != 0", "--claim", "random.random() < 0.5",
                          "--seed", 42, "--label", "quick", code=1)
        log = self.saved_report(report)
        self.assertEqual(log.name, "002-quick.json")
        self.assertTrue((ws / report["reproducibility"]["snapshot_script"]).is_file())
        self.assertEqual(self.reproduced(log)["rerun"]["counterexamples"], report["counterexamples"])

    def test_standalone_bundle_moves_and_survives_deleted_source(self):
        self.script.write_text("from qed_falsify import report\nreport(2)\n")
        log = self.saved_report(self.save())
        self.assertEqual(log, self.bundle / "report.json")
        self.assertEqual(json.loads(log.read_bytes())["reproducibility"]["snapshot_script"], "script.py")
        self.script.unlink()
        moved = self.root / "archive" / "moved"
        moved.parent.mkdir()
        self.bundle.rename(moved)
        self.reproduced(moved)
        self.reproduced(moved / "report.json")

    def test_self_modifying_script_and_both_bundle_destinations(self):
        ws = self.root / ".math-research"
        ws.mkdir()
        source = (b"from pathlib import Path\nfrom qed_falsify import report\n"
                  b"Path(__file__).write_text('pass')\nreport(1)\n")
        self.script.write_bytes(source)
        result = self.save("--label", "edit")
        self.assertEqual([warning["code"] for warning in result["warnings"]], ["script_modified_during_run"])
        self.assertEqual(self.saved_report(result), self.bundle / "report.json")
        for directory, log in ((self.bundle, self.bundle), (ws / "falsify/001-edit.bundle", ws / "falsify/001-edit.json")):
            self.reproduced(log)
            self.assertEqual((directory / "script.py").read_bytes(), source)

    def test_arguments_inputs_and_original_script_location(self):
        sub = self.root / "sub"
        sub.mkdir()
        self.script = sub / "experiment.py"
        data = sub / "data" / "values"
        data.parent.mkdir()
        data.write_bytes(b"\x00\xff")
        self.script.write_text("import sys\nfrom pathlib import Path\nfrom qed_falsify import report\n"
                               "assert Path(__file__).parent == Path.cwd()\n"
                               "report(1, [[Path(sys.argv[1]).read_bytes().hex(), *sys.argv[2:]]])\n")
        report = self.save("--input", data, "--script-arg", "data/values", "--script-arg=--flag",
                           "--script-arg", "a b", code=1)
        repro = report["reproducibility"]
        self.assertEqual(repro["script_args"], ["data/values", "--flag", "a b"])
        entry, = repro["inputs"]
        self.assertEqual(entry["staged_path"], "data/values")
        self.assertEqual(entry["sha256"], "sha256:" + hashlib.sha256(data.read_bytes()).hexdigest())
        self.assertEqual(entry["bytes"], 2)
        self.assertEqual((self.bundle / entry["snapshot"]).read_bytes(), data.read_bytes())
        self.assertEqual(report["counterexamples"], [["00ff", "--flag", "a b"]])
        data.unlink()
        self.reproduced(self.bundle)
        for invalid in (data, data.parent):
            with self.subTest(path=invalid):
                self.assertIn("regular file", self.cli(self.script, "--input", invalid, code=2)["error"])

    def test_seed_and_metadata(self):
        self.script.write_text("import random\nfrom fractions import Fraction\n"
                               "from qed_falsify import seed_rng, report\ns = seed_rng()\n"
                               "report(1, [random.randrange(100000)], seed=s, scope='sample', "
                               "metadata={'q': Fraction(1, 3)})\n")
        report = self.save("--seed", 42, "--scope", "fallback", code=1)
        self.assertEqual(report["counterexamples"], [random.Random(42).randrange(100000)])
        self.assertEqual((report["seed"], report["scope"], report["metadata"]),
                         (42, "sample", {"q": "Fraction(1, 3)"}))
        self.env["QED_FALSIFY_SEED"] = "953"
        self.reproduced(self.bundle)

    def test_no_seed_clears_shell_environment(self):
        self.script.write_text("import os\nfrom qed_falsify import report\n"
                               "report(1, [os.environ.get('QED_FALSIFY_SEED')])\n")
        report = self.save(code=1)
        self.assertIsNone(report["reproducibility"]["seed"])
        self.assertEqual(report["counterexamples"], [None])
        self.env["QED_FALSIFY_SEED"] = "7"
        self.reproduced(self.bundle)

    def test_tampered_snapshots_never_execute(self):
        ws = self.root / ".math-research"
        ws.mkdir()
        sentinel = self.root / "executed"
        self.script.write_text(f"from pathlib import Path\nPath({str(sentinel)!r}).touch()\n")
        data = self.root / "data"
        data.write_bytes(b"1")
        original = self.cli(self.script, "--label", "exp1", "--input", data)
        log = self.saved_report(original)
        sentinel.unlink()
        repro = original["reproducibility"]
        for rel in (repro["snapshot_script"], repro["inputs"][0]["snapshot"]):
            with self.subTest(path=rel):
                file = ws / rel
                frozen = file.read_bytes()
                file.write_bytes(frozen + b" ")
                self.assert_tampered(log, sentinel)
                file.unlink()
                self.assert_tampered(log, sentinel)
                file.write_bytes(frozen)
        for field in ("snapshot_script", "snapshot", "staged_path"):
            for bad in ("../escape", str(sentinel), "a/../b"):
                with self.subTest(field=field, bad=bad):
                    changed = copy.deepcopy(original)
                    meta = changed["reproducibility"]
                    (meta if field == "snapshot_script" else meta["inputs"][0])[field] = bad
                    log.write_text(json.dumps(changed))
                    self.assert_tampered(log, sentinel)
        log.write_text(json.dumps(original))
        frozen_input = ws / repro["inputs"][0]["snapshot"]
        frozen_input.unlink()
        frozen_input.symlink_to(data)
        self.assert_tampered(log, sentinel)

    def assert_tampered(self, log, sentinel):
        result = self.cli("--rerun", log, code=1)
        self.assertEqual((result["status"], result["integrity_ok"], result["matched"]), ("tampered", False, False))
        self.assertTrue(result["integrity_errors"])
        self.assertFalse(sentinel.exists())

    def test_legacy_missing_and_invalid_json(self):
        log = self.root / "legacy.json"
        log.write_text('{"verdict":"counterexample_found"}')
        self.assertIn("no frozen snapshot", self.cli("--rerun", log, code=2)["error"])
        log.write_text("{")
        self.cli("--rerun", log, code=2)
        log.unlink()
        self.cli("--rerun", log, code=2)

    def test_clean_room_mismatch_and_informational_environment_diff(self):
        (self.root / "local-only").touch()
        self.script.write_text("from pathlib import Path\nfrom qed_falsify import report\n"
                               "report(int(Path('local-only').exists()))\n")
        report = self.save()
        result = self.cli("--rerun", self.bundle, code=1)
        self.assertEqual((result["status"], result["matched"], result["integrity_ok"]), ("mismatch", False, True))
        self.assertEqual(result["mismatches"], [{"field": "checked", "expected": 1, "actual": 0}])
        log = Path(report.pop("logged_to"))
        report["checked"] = 0
        report["reproducibility"]["python_version"] = "older"
        log.write_text(json.dumps(report))
        self.assertEqual(self.reproduced(log)["environment_diffs"][0]["field"], "python_version")

    def test_sequence_uses_largest_existing_prefix(self):
        ws = self.root / ".math-research"
        ws.mkdir()
        self.script.write_text("pass")
        first, second = (self.saved_report(self.cli(self.script, "--label", "exp")) for _ in range(2))
        first.unlink()
        saved = second.read_bytes()
        third = self.saved_report(self.cli(self.script, "--label", "!!!"))
        self.assertEqual((second.name, third.name), ("002-exp.json", "003-run.json"))
        self.assertEqual(second.read_bytes(), saved)

    def test_float_warnings_and_exact_arithmetic(self):
        for claim, code, warned in (("0.1 + 0.2 == 0.3", 1, True), ("1/n > 0", 0, True),
                                    ("2*factorial(n) < n**n", 0, False),
                                    ("Fraction(1,5) + Fraction(2,5) == Fraction(3,5)", 0, False)):
            with self.subTest(claim=claim):
                report = self.cli("--forall", "n=range(3,5)", "--claim", claim, code=code)
                self.assertEqual([w["code"] for w in report["warnings"]], ["floating_point_risk"] if warned else [])
        self.assertEqual(_check_float_soundness("from math import sqrt\nx = sqrt(3)\nx > 0")[0]["lines"], [3])
        self.assertEqual(_check_float_soundness("forall([], '1 / n > 0')")[0]["lines"], [1])
        for name in ("Fraction", "Rational", "arb", "S", "fmpq"):
            self.assertEqual(_check_float_soundness(f"x = {name}(1)\nx / 2 > 0"), [])
        self.assertEqual(_check_float_soundness("print(round(time.time() + 0.1, 2))"), [])
        self.assertEqual(_check_float_soundness("if (:"), [])

    def test_backends_and_conflicting_modes(self):
        info = self.cli("--backends")
        self.assertTrue(info["ok"])
        self.assertEqual(info["python_version"], ".".join(map(str, sys.version_info[:3])))
        self.assertEqual(set(info["packages"]), {"sympy", "numpy", "python-flint", "z3-solver", "python-sat"})
        self.assertEqual(set(info["tools"]), {"geng", "sage"})
        self.assertNotIn(str(Path.home()), json.dumps(info))
        self.script.write_text("pass")
        report = self.save("--input", self.script)
        self.assertNotIn(str(self.root), json.dumps(report["reproducibility"]))
        for flags in (("--backends", "--claim", "True"), ("--rerun", self.bundle, self.script),
                      ("--rerun", self.bundle, "--backends"), ("--backends", "--forall", "n=[1]")):
            self.cli(*flags, code=2)
        with patch.object(backends, "which", return_value=None) as which:
            backends.probe_backends(sys.executable, include_tool_versions=False)
            self.assertEqual(which.call_count, 2)
            backends.probe_backends(sys.executable, include_tool_versions=False)
            self.assertEqual(which.call_count, 2)

    def test_workspace_snapshots_must_belong_to_the_log(self):
        ws = self.root / ".math-research"
        ws.mkdir()
        sentinel = self.root / "executed"
        self.script.write_text(f"from pathlib import Path\nPath({str(sentinel)!r}).touch()\n")
        data = self.root / "data"
        data.write_bytes(b"same bytes")
        report = self.cli(self.script, "--label", "owned", "--input", data)
        log = self.saved_report(report)
        sentinel.unlink()
        repro = report["reproducibility"]
        for name in (repro["snapshot_script"], repro["inputs"][0]["snapshot"]):
            with self.subTest(snapshot=name):
                snapshot = ws / name
                sibling = ws / snapshot.name
                snapshot.rename(sibling)
                snapshot.symlink_to(sibling)
                self.assert_tampered(log, sentinel)
                snapshot.unlink()
                sibling.rename(snapshot)
        owner = ws / repro["bundle_dir"]
        sibling = owner.with_name("sibling.bundle")
        owner.rename(sibling)
        owner.symlink_to(sibling, target_is_directory=True)
        self.assert_tampered(log, sentinel)

    def test_workspace_bundle_dir_must_name_the_owning_bundle(self):
        ws = self.root / ".math-research"
        ws.mkdir()
        sentinel = self.root / "executed"
        self.script.write_text(f"from pathlib import Path\nPath({str(sentinel)!r}).touch()\n")
        log = self.saved_report(self.cli(self.script, "--label", "exp"))
        sibling = self.saved_report(self.cli(self.script, "--label", "other")).with_suffix(".bundle")
        self.assertEqual(log.name, "001-exp.json")
        self.assertTrue(sibling.is_dir())
        sentinel.unlink()
        original = json.loads(log.read_bytes())
        repro = original["reproducibility"]
        owner = log.with_suffix(".bundle")
        alias = owner.with_name("alias.bundle")
        alias.symlink_to(owner, target_is_directory=True)
        for declared in (sibling.relative_to(ws).as_posix(), alias.relative_to(ws).as_posix(),
                         str(owner), "falsify/../falsify/001-exp.bundle", None, 1):
            with self.subTest(declared=declared):
                repro["bundle_dir"] = declared
                log.write_text(json.dumps(original))
                self.assert_tampered(log, sentinel)
        del repro["bundle_dir"]
        log.write_text(json.dumps(original))
        self.assert_tampered(log, sentinel)

    def test_standalone_bundle_dir_consistency(self):
        sentinel = self.root / "executed"
        self.script.write_text(f"from pathlib import Path\nPath({str(sentinel)!r}).touch()\n")
        log = self.saved_report(self.save())
        original = json.loads(log.read_bytes())
        repro = original["reproducibility"]
        sentinel.unlink()
        repro["bundle_dir"] = "other"
        log.write_text(json.dumps(original))
        self.assert_tampered(log, sentinel)
        repro["bundle_dir"] = None
        log.write_text(json.dumps(original))
        self.reproduced(log)
        del repro["bundle_dir"]
        log.write_text(json.dumps(original))
        self.reproduced(log)

    def test_bool_and_integer_witnesses_mismatch(self):
        (self.root / "original").touch()
        self.script.write_text("from pathlib import Path\nfrom qed_falsify import report\n"
                               "report(1, [[True if Path('original').exists() else 1]])\n")
        self.save(code=1)
        replay = self.cli("--rerun", self.bundle, code=1)
        self.assertEqual(replay["status"], "mismatch")
        diff, = replay["mismatches"]
        self.assertEqual(diff["field"], "counterexamples")
        self.assertIs(diff["expected"][0][0], True)
        self.assertIs(type(diff["actual"][0][0]), int)
        self.assertEqual(diff["actual"][0][0], 1)

    def test_duplicate_json_keys_rejected_before_snapshot_checks(self):
        self.script.write_text("pass")
        log = self.saved_report(self.save())
        original = log.read_text()
        (self.bundle / "script.py").unlink()
        for key in ("label", "snapshot_script"):
            with self.subTest(key=key):
                log.write_text(original.replace(f'"{key}":', f'"{key}": null, "{key}":', 1))
                self.assertIn(f"duplicate JSON key: {key}", self.cli("--rerun", log, code=2)["error"])

    def test_dual_destination_failure_allows_identical_retry(self):
        ws = self.root / ".math-research"
        ws.mkdir()
        logs = ws / "falsify"
        logs.touch()
        self.script.write_text("pass")
        data = self.root / "data"
        data.touch()
        args = ("--label", "retry", "--input", data)
        self.save(*args, code=2)
        for name in ("script.py", "inputs", "report.json"):
            self.assertFalse((self.bundle / name).exists())
        logs.unlink()
        self.save(*args)
        self.reproduced(self.bundle)
        self.reproduced(logs / "001-retry.json")

    def test_dual_publication_rolls_back_on_final_rename_failure(self):
        ws = self.root / ".math-research"
        ws.mkdir()
        self.bundle.mkdir()
        keep = self.bundle / "unrelated.txt"
        keep.write_text("preserve")
        log = ws / "falsify/001-retry.json"
        rename = Path.rename

        def fail_workspace_log(source, destination):
            if destination == log:
                raise OSError("workspace log write failed")
            return rename(source, destination)

        args = ({"label": "retry", "reproducibility": {}}, b"pass", [], self.bundle)
        with patch.object(falsify_bundle.paths, "find_workspace", return_value=ws):
            with patch.object(Path, "rename", fail_workspace_log), self.assertRaises(OSError):
                falsify_bundle.save_bundles(*args)
            self.assertFalse(log.with_suffix(".bundle").exists())
            self.assertFalse((self.bundle / "report.json").exists())
            falsify_bundle.save_bundles(*args)
        self.assertTrue(log.is_file())
        self.assertEqual(keep.read_text(), "preserve")

    def test_changed_and_deleted_inputs_keep_pre_run_snapshots(self):
        for name in ("changed", "deleted"):
            (self.root / name).write_bytes(b"before")
        self.script.write_text("from pathlib import Path\nPath('changed').write_bytes(b'after')\n"
                               "Path('deleted').unlink()\n")
        report = self.save("--input", "changed", "--input", "deleted")
        self.assertEqual([(w["code"], w["input"]) for w in report["warnings"]],
                         [("input_modified_during_run", name) for name in ("changed", "deleted")])
        for entry in report["reproducibility"]["inputs"]:
            self.assertEqual((self.bundle / entry["snapshot"]).read_bytes(), b"before")
        self.reproduced(self.bundle)

    def test_invalid_reported_seed_falls_back_and_replays(self):
        for seed, flags, expected in (("42", [], None), (True, ["--seed", "17"], 17)):
            with self.subTest(seed=seed):
                self.bundle = self.root / str(seed)
                self.script.write_text(f"from qed_falsify import report\nreport(1, seed={seed!r})\n")
                report = self.save(*flags)
                self.assertEqual(report["seed"], expected)
                self.assertEqual(report["reproducibility"]["seed"], expected)
                self.assertEqual([w["code"] for w in report["warnings"]], ["invalid_reported_seed"])
                self.reproduced(self.bundle)

    def test_restored_input_and_identical_script_replacement_warn(self):
        data = self.root / "data"
        data.write_text("7")
        (self.root / "alias").symlink_to(data)
        self.script.write_text("from pathlib import Path\nfrom qed_falsify import report\n"
                               "p = Path('alias')\np.write_text('9')\nchecked = int(p.read_text())\n"
                               "p.write_text('7')\ns = Path(__file__)\nt = s.with_suffix('.tmp')\n"
                               "t.write_bytes(s.read_bytes())\nt.replace(s)\nreport(checked)\n")
        report = self.save("--input", "alias")
        self.assertEqual(report["checked"], 9)
        self.assertEqual(data.read_text(), "7")
        self.assertEqual([w["code"] for w in report["warnings"]],
                         ["script_modified_during_run", "input_modified_during_run"])
        entry, = report["reproducibility"]["inputs"]
        self.assertEqual((self.bundle / entry["snapshot"]).read_text(), "7")

    def test_float_guard_respects_function_and_comprehension_scope(self):
        self.assertEqual(_check_float_soundness("def f():\n    x = 1.0\ndef g(x):\n    return x > 1"), [])
        warnings = _check_float_soundness("x = 1.0\n[x > 1 for x in range(4)]\nx > 1")
        self.assertEqual(warnings[0]["lines"], [3])
        self.assertEqual(_check_float_soundness("x = 1.0\ng = lambda x: x > 1"), [])
        self.assertEqual(_check_float_soundness("[x > 1 for x in [1.5]]")[0]["lines"], [1])

    def test_quick_float_guard_inspects_setup_helper(self):
        report = self.cli("--forall", "n=[2]", "--setup", "def g(n): return float(n) > 1", "--claim", "g(n)")
        self.assertEqual([w["code"] for w in report["warnings"]], ["floating_point_risk"])

    def test_quick_float_guard_follows_only_referenced_setup_bindings(self):
        cases = [
            ("def g(n): return float(n)", "g(n) > 0", None, True),
            ("def unused(n): return float(n) > 0", "n > 0", None, False),
            ("def n(): return 1.5 > 0", "n > 0", None, False),
            ("g = lambda n: n / 2", "g(n) > 0", None, True),
            ("def outer(n): return inner(n)\ndef inner(n): return math.sqrt(n)\nlimit = outer(4)",
             "n > 0", "limit > 0", True),
            ("def g(n): return float(n) > 0\nunused = g(2)", "n > 0", None, False),
            ("def g(n): return float(n) > 0\nselected = g(2)", "selected", None, True),
        ]
        for setup, claim, where, warned in cases:
            with self.subTest(setup=setup, claim=claim, where=where):
                flags = ("--where", where) if where else ()
                report = self.cli("--forall", "n=[2]", "--setup", setup, "--claim", claim, *flags)
                self.assertEqual([w["code"] for w in report["warnings"]], ["floating_point_risk"] if warned else [])

    def test_script_float_guard_tracks_function_return_expressions(self):
        for expression in ("float(n)", "1.5", "n / 2", "math.sqrt(n)"):
            with self.subTest(expression=expression):
                self.script.write_text(f"import math\ndef g(n):\n    x = {expression}\n    return x\ng(2) > 0\n")
                report = self.cli(self.script)
                warning, = report["warnings"]
                self.assertEqual((warning["code"], warning["lines"]), ("floating_point_risk", [5]))

    def test_corrupt_distribution_metadata_is_isolated(self):
        venv = Path(self.env["QED_HOME"]) / "venv"
        subprocess.run([sys.executable, "-m", "venv", "--without-pip", str(venv)], check=True)
        packages, = venv.glob("lib/python*/site-packages")
        for name, content in (("numpy", b"\xff"), ("sympy", b"Name: sympy\nVersion: 1.2\n")):
            distribution = packages / f"{name}-1.2.dist-info"
            distribution.mkdir()
            (distribution / "METADATA").write_bytes(content)
        self.script.write_text("pass")
        for info in (self.cli("--backends"), self.save()["reproducibility"]):
            self.assertEqual(info["packages"]["sympy"], "1.2")
            self.assertIsNone(info["packages"]["numpy"])

    def test_failed_interpreter_probe_returns_structured_metadata(self):
        binary = Path(self.env["QED_HOME"]) / "venv/bin/python"
        binary.parent.mkdir(parents=True)
        for commands in ("exit 42", "echo malformed"):
            with self.subTest(commands=commands):
                binary.write_text("#!/bin/sh\n" + commands + "\n")
                binary.chmod(0o755)
                info = self.cli("--backends")
                self.assertEqual(info["python_probe"], "probe_failed")
                self.assertEqual(info["packages"], dict.fromkeys(backends.PACKAGES))

    def sage_stub(self, commands):
        binary = Path(self.env["QED_HOME"]) / "bin/sage"
        binary.parent.mkdir(parents=True)
        binary.write_text("#!/bin/sh\n" + commands + "\n")
        binary.chmod(0o755)

    def test_slow_sage_version_is_never_invoked_during_capture_or_replay(self):
        self.env["SAGE_MARKER"] = str(self.root / "sage-invoked")
        self.sage_stub('touch "$SAGE_MARKER"\nsleep 3\necho "Sage version 1.2"')
        self.script.write_text("pass")
        report = self.save()
        self.assertEqual(report["reproducibility"]["tools"]["sage"], "available")
        self.reproduced(self.bundle)
        self.assertFalse(Path(self.env["SAGE_MARKER"]).exists())

    def test_failed_external_version_probe(self):
        self.sage_stub('echo "Sage version 1.2"\nexit 42')
        self.assertEqual(self.cli("--backends")["tools"]["sage"], "probe_failed")
        with patch.object(backends, "which", return_value="sage"), patch.object(
                subprocess, "run", side_effect=subprocess.TimeoutExpired("sage", 5)):
            self.assertEqual(backends._tool_version("sage", "--version", 5, True), "probe_failed")

    def test_helper_contract(self):
        with self.assertRaises(TypeError):
            helper.arb_strictly_positive(0.1)
        with patch.dict(os.environ, QED_FALSIFY_SEED="invalid"):
            self.assertIsNone(helper.get_seed())
            numpy = Mock()
            with patch.dict(sys.modules, numpy=numpy), patch.object(random, "seed") as seed:
                self.assertEqual(helper.seed_rng(-1), -1)
                seed.assert_called_once_with(-1)
                numpy.random.seed.assert_called_once_with(2**32 - 1)
