"""Acceptance tests for exploration, evidence, and the handoff to a locked target."""

import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import textwrap
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

from helpers import ROOT, cli, cli_json
from qed import conjecture, workspace


class Conjectures(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.ws = self.root / ".math-research"
        self.ws.mkdir()
        self.env = dict(os.environ, PYTHONPATH=str(ROOT / "src"), PYTHONDONTWRITEBYTECODE="1",
                        QED_HOME=str(self.root / "qed-home"))

    def command(self, *args):
        return cli_json("conjecture", *args, "--workspace", str(self.ws))

    def run_cli(self, *args):
        return subprocess.run([sys.executable, "-m", "qed", *args], cwd=self.ws, env=self.env,
                              capture_output=True, text=True, timeout=30)

    def add(self, name="C1", *args):
        rc, result = self.command("add", "--id", name, "--statement", f"Claim {name}", *args)
        self.assertEqual(rc, 0, result)
        return result["conjecture"]

    def snapshot(self):
        names = ("conjectures.json", "conjectures.md", "verified_ledger.json", "verified_ledger.md")
        return {name: (self.ws / name).read_bytes() for name in names if (self.ws / name).is_file()}

    def rejected(self, code, *args):
        before = self.snapshot()
        rc, result = self.command(*args)
        self.assertEqual(rc, code, result)
        if code == 1:
            self.assertTrue(result["error"].startswith("REFUSED:"), result)
        self.assertEqual(self.snapshot(), before)

    def log(self, name, data):
        (self.ws / name).write_text(json.dumps(data))
        return name

    def witness(self):
        return self.log("witness.json", {"verdict": "counterexample_found", "counterexamples": [{"n": 3}],
                                         "errors": []})

    def clean_smaller(self):
        return {"schema_version": 2, "verdict": "no_counterexample", "exhausted": True, "checked": 3,
                "scope": "0 <= n < 3", "errors": [], "undefined": [], "counterexamples": [],
                "reproducibility": {"exhaustive": True, "script_sha256": "sha256:" + "b" * 64}}

    def test_variant_tree_validation_and_filter(self):
        self.add()
        self.add("other")
        child = self.add("child", "--parent", "C1", "--change", "drop parity", "--domain", "integers",
                         "--quantifiers", "forall n")
        self.assertEqual((child["parent"], child["change"], child["domain"], child["quantifiers"]),
                         ("C1", "drop parity", "integers", "forall n"))
        for name in ("C1", "../bad", "a/b", "", "a" * 65):
            self.rejected(2, "add", "--id", name, "--statement", "Claim")
        self.rejected(2, "add", "--id", "new", "--statement", "   ")
        self.rejected(2, "add", "--id", "new", "--statement", "Claim", "--parent", "missing")
        self.assertEqual(self.command("status", "--id", "child", "--state", "testing")[0], 0)
        md = (self.ws / "conjectures.md").read_text()
        self.assertIn("  - **child** [testing]", md)
        self.assertLess(md.index("**child**"), md.index("**other**"))
        self.assertIn("drop parity", md)
        self.assertEqual(self.run_cli("conjecture", "list").stdout, md)
        state = self.snapshot()
        self.command("status", "--id", "child", "--state", "testing")
        self.assertEqual(self.snapshot(), state)
        rc, view = self.command("list", "--status", "testing")
        self.assertEqual((rc, view["version"], view["conjectures"]), (0, 1, [dict(child, status="testing")]))
        view = self.run_cli("conjecture", "list", "--status", "testing").stdout
        self.assertIn("**child**", view)
        self.assertNotIn("**other**", view)

    def test_duplicate_record_keys(self):
        self.add()
        record = self.ws / "conjectures.json"
        record.write_text(record.read_text().replace('"status":', '"status":"refuted", "status":'))
        self.rejected(2, "add", "--id", "C2", "--statement", "Claim")
        self.rejected(2, "list")

    def test_inconsistent_variant_states_block_reads_and_mutations(self):
        variant = self.add()
        self.add("C2")
        data = json.loads((self.ws / "conjectures.json").read_text())
        fingerprint = "sha256:" + "0" * 64
        cases = [
            {"status": None}, {"status": "unknown"}, {"status": "unknown", "refutation": {"counterexample": 3}},
            {"status": "open", "refutation": {"counterexample": 3}}, {"status": "refuted"},
            {"status": "refuted", "refutation": {}}, {"status": "refuted", "refutation": [3]},
            {"status": "promoted", "lock_fingerprint": fingerprint},
            {"status": "promoted", "promoted_theorem": "  ", "lock_fingerprint": fingerprint},
            {"status": "promoted", "promoted_theorem": "Test.main"},
            {"status": "promoted", "promoted_theorem": "Test.main", "lock_fingerprint": "damaged"},
        ]
        for fields in cases:
            with self.subTest(fields=fields):
                data["conjectures"][0] = dict(variant, **fields)
                self.log("conjectures.json", data)
                self.rejected(2, "list")
                self.rejected(2, "status", "--id", "C2", "--state", "testing")

    def test_promote_refuses_invalid_locks(self):
        self.add()
        project = self.ws / "lean"
        project.mkdir()
        promote = ("promote", "--id", "C1", "-t", "Test.main")
        self.rejected(1, *promote)
        fingerprint = "sha256:" + "a" * 64
        valid = json.dumps({"targets": {"Test.main": {"fingerprint": fingerprint}}})
        cases = ["{", "[]", "{}", '{"targets":[]}', '{"targets":{}}',
                 valid.replace('"targets":', '"targets": {}, "targets":'),
                 valid.replace('"fingerprint":', '"fingerprint": null, "fingerprint":')]
        bad_fingerprints = [None, 42, "damaged", "a" * 64, fingerprint[:-1], "sha256:" + "A" * 64, fingerprint + "\n"]
        for target in [None, [], {}] + [{"fingerprint": value} for value in bad_fingerprints]:
            cases.append(json.dumps({"targets": {"Test.main": target}}))
        for raw in cases:
            with self.subTest(raw=raw):
                (project / "qed-lock.json").write_text(raw)
                self.rejected(1, *promote)

    def test_real_bundle_refutation_and_ledger_sync(self):
        self.add()
        run = self.run_cli("falsify", "--forall", "n=range(4)", "--claim", "n < 3", "--label", "C1",
                           "--scope", "n from 0 through 3", "--json")
        self.assertEqual(run.returncode, 1, run.stderr)
        log = json.loads(run.stdout)
        path = Path(log["logged_to"]).relative_to(self.ws).as_posix()
        rc, result = self.command("refute", "--id", "C1", "--evidence", path, "--exclude",
                                  "--witness-summary", "fails at three")
        self.assertEqual(rc, 0, result)
        variant = result["conjecture"]
        self.assertEqual(variant["status"], "refuted")
        ref = variant["refutation"]
        self.assertEqual((ref["evidence"], ref["checked"], ref["scope"]), (path, log["checked"], log["scope"]))
        for key in ("script_sha256", "snapshot_script"):
            self.assertEqual(ref[key], log["reproducibility"][key])
        self.assertTrue((self.ws / ref["snapshot_script"]).is_file())
        self.assertIn("fails at three", (self.ws / "conjectures.md").read_text())
        self.assertFalse(variant["minimality"]["claimed"])
        excluded = json.loads((self.ws / "verified_ledger.json").read_text())["excluded"]
        self.assertEqual(len(excluded), 1)
        self.assertEqual((excluded[0]["claim"], excluded[0]["counterexample"], excluded[0]["evidence"]),
                         ("Claim C1", {"n": 3}, path))
        self.assertIn("**False:** Claim C1", (self.ws / "verified_ledger.md").read_text())

    def test_refuse_invalid_refutation_logs_without_mutation(self):
        self.add()
        good = {"verdict": "counterexample_found", "errors": [], "counterexamples": [{"n": 3}]}
        for change in ({"verdict": "no_counterexample"}, {"verdict": "error"}, {"verdict": "undefined"},
                       {"errors": [{}]}, {"errors": False}, {"counterexamples": []},
                       {"counterexamples": [{"_error": "not defined"}]}, {"counterexamples": "string"}):
            with self.subTest(change=change):
                log = self.log("bad.json", dict(good, **change))
                self.rejected(1, "refute", "--id", "C1", "--evidence", log, "--exclude")
        for text in ('{"verdict":"error","verdict":"counterexample_found","counterexamples":[1]}', '[1]', '{'):
            (self.ws / "bad.json").write_text(text)
            self.rejected(1, "refute", "--id", "C1", "--evidence", "bad.json", "--exclude")
        self.rejected(1, "refute", "--id", "C1", "--evidence", "absent.json")

    def test_undefined_in_witness_log_must_be_a_list_for_both_commands(self):
        self.add()
        witness = self.witness()
        log = json.loads((self.ws / witness).read_text())
        refute = ("refute", "--id", "C1", "--evidence", witness)
        exclude = ("ledger", "exclude", "--claim", "Claim C1", "--evidence", witness)
        for value in (None, "boom"):
            with self.subTest(value=value):
                self.log(witness, dict(log, undefined=value))
                self.rejected(1, *refute)
                before = self.snapshot()
                run = self.run_cli(*exclude)
                self.assertEqual(run.returncode, 1, run.stderr)
                self.assertTrue(run.stdout.startswith("REFUSED:"), run.stdout)
                self.assertEqual(self.snapshot(), before)
        for value in ([], [{"n": 0}]):
            self.log(witness, dict(log, undefined=value))
            self.assertEqual(self.command(*refute)[0], 0)
            self.assertEqual(self.run_cli(*exclude).returncode, 0)

    def test_distinct_claims_can_share_evidence_and_retry(self):
        witness = self.witness()
        args = ("--evidence", witness, "--exclude")
        for name in ("C1", "C2"):
            self.add(name)
            self.assertEqual(self.command("refute", "--id", name, *args)[0], 0)
        ledger = json.loads((self.ws / "verified_ledger.json").read_text())
        self.assertCountEqual([(e["claim"], e["evidence"]) for e in ledger["excluded"]],
                              [("Claim C1", witness), ("Claim C2", witness)])
        md = (self.ws / "verified_ledger.md").read_text()
        for name in ("C1", "C2"):
            self.assertEqual(md.count(f"**False:** Claim {name}"), 1)
        before = self.snapshot()
        with patch.object(workspace.time, "strftime", return_value="later"):
            self.assertEqual(self.command("refute", "--id", "C1", *args)[0], 0)
        self.assertEqual(self.run_cli("ledger", "exclude", "--claim", "Claim C2", "--evidence", witness).returncode, 0)
        self.assertEqual(self.snapshot(), before)

    def test_non_finite_json_numbers_rejected_in_all_record_types(self):
        self.add()
        conjectures = self.ws / "conjectures.json"
        original = conjectures.read_text()
        ledger = self.ws / "verified_ledger.json"
        project = self.ws / "lean"
        project.mkdir()
        fingerprint = "sha256:" + "b" * 64
        targets = {"Test.main": {"fingerprint": fingerprint}}
        args = ("refute", "--id", "C1", "--evidence", "witness.json", "--exclude")
        for token in ("NaN", "Infinity", "-Infinity", "1e999"):
            with self.subTest(token=token):
                (self.ws / "witness.json").write_text('{"verdict":"counterexample_found","counterexamples":[' + token + ']}')
                self.rejected(1, *args)
                self.witness()
                extra = '{"extra":' + token + ','
                lock = json.dumps({"targets": targets})
                (project / "qed-lock.json").write_text(extra + lock[1:])
                self.rejected(1, "promote", "--id", "C1", "-t", "Test.main")
                conjectures.write_text(extra + original[1:])
                self.rejected(2, "list")
                conjectures.write_text(original)
                ledger.write_text(extra + '"version":1,"entries":[]}')
                self.rejected(2, *args)
                ledger.unlink()

    def test_serialization_rejects_non_finite_values_before_publication(self):
        self.add()
        witness = self.witness()
        ref = {"evidence": witness, "scope": float("nan")}
        with patch.object(conjecture, "_reference", return_value=ref):
            self.rejected(2, "refute", "--id", "C1", "--evidence", witness, "--exclude")
        ledger = {"version": 1, "entries": [], "extra": float("inf")}
        with patch.object(workspace, "load_ledger", return_value=ledger):
            self.rejected(2, "refute", "--id", "C1", "--evidence", witness, "--exclude")

    def test_failed_exclusion_and_failed_publication_roll_back(self):
        self.add()
        args = ("refute", "--id", "C1", "--exclude", "--evidence", self.witness())
        (self.ws / "verified_ledger.json").write_text("{")
        self.rejected(2, *args)
        (self.ws / "verified_ledger.json").unlink()
        (self.ws / "verified_ledger.md").write_bytes(b"# Verified ledger\r\n")
        publish = workspace.atomic_write

        order = ["conjectures.json", "conjectures.md", "verified_ledger.json", "verified_ledger.md"]
        for index, name in enumerate(order):
            with self.subTest(failure=name):
                writes = []

                def fail_write(path, content):
                    writes.append(path.name)
                    if path.name == name:
                        raise OSError("injected publication error")
                    publish(path, content)

                md = self.ws / "conjectures.md"
                before = md.stat()
                with patch.object(workspace, "atomic_write", side_effect=fail_write):
                    self.rejected(2, *args)
                self.assertEqual(writes[:index + 1], order[:index + 1])
                if index == 0:
                    self.assertEqual(writes, [name])
                    self.assertEqual((md.stat().st_ino, md.stat().st_mtime_ns), (before.st_ino, before.st_mtime_ns))

    def test_interrupted_exclusion_can_sync_on_retry(self):
        self.add()
        args = ("refute", "--id", "C1", "--evidence", self.witness(), "--exclude")
        script = textwrap.dedent("""
            import os, sys
            from qed import cli, workspace
            stop_at = sys.argv.pop(1)
            publish = workspace.atomic_write
            def stop_after_write(path, content):
                publish(path, content)
                if path.name == stop_at:
                    os._exit(75)
            workspace.atomic_write = stop_after_write
            sys.exit(cli.main(sys.argv[1:]))
        """)
        for stop_at in ("conjectures.md", "verified_ledger.json"):
            run = subprocess.run([sys.executable, "-c", script, stop_at, "conjecture", *args], cwd=self.ws,
                                 env=self.env, capture_output=True, text=True, timeout=30)
            self.assertEqual(run.returncode, 75, run.stderr)
            self.assertEqual(self.command("list")[1]["conjectures"][0]["status"], "refuted")
            self.assertEqual((self.ws / "verified_ledger.json").exists(), stop_at == "verified_ledger.json")
            self.assertFalse((self.ws / "verified_ledger.md").exists())
        for _ in range(2):
            self.assertEqual(self.command(*args)[0], 0)
        excluded = json.loads((self.ws / "verified_ledger.json").read_text())["excluded"]
        self.assertEqual([entry["claim"] for entry in excluded], ["Claim C1"])
        self.assertEqual((self.ws / "verified_ledger.md").read_text().count("**False:** Claim C1"), 1)

    def test_minimality_requires_exhaustive_clean_nonempty_search(self):
        self.add()
        args = ("refute", "--id", "C1", "--evidence", self.witness(), "--exclude")
        self.rejected(1, *args, "--minimal")
        clean = self.clean_smaller()
        valid = self.log("clean.json", clean)
        for change in ({"exhausted": False}, {"exhausted": 1}, {"verdict": "error"},
                       {"verdict": "counterexample_found"}, {"checked": 0}, {"checked": True}, {"checked": 1.0},
                       {"errors": ["error"]}, {"errors": False}, {"undefined": [0]}, {"undefined": None},
                       {"counterexamples": [1]}, {"reproducibility": {"exhaustive": False}},
                       {"reproducibility": {"exhaustive": 1}}, {"reproducibility": None}):
            with self.subTest(change=change):
                bad = self.log("bad.json", dict(clean, **change))
                self.rejected(1, *args, "--minimal", "--minimal-evidence", valid, "--minimal-evidence", bad)
                self.rejected(1, *args, "--minimal-evidence", bad)
        for field in ("reproducibility", "checked", "errors", "undefined"):
            bad = self.log("bad.json", {k: v for k, v in clean.items() if k != field})
            self.rejected(1, *args, "--minimal-evidence", bad)
        duplicate = json.dumps(clean).replace('"exhaustive": true', '"exhaustive": false, "exhaustive": true')
        (self.ws / "bad.json").write_text(duplicate)
        self.rejected(1, *args, "--minimal", "--minimal-evidence", "bad.json")
        self.rejected(1, *args, "--minimal-evidence", "no-file.json")
        os.mkfifo(self.ws / "pipe")
        self.rejected(1, *args, "--minimal-evidence", "pipe")

        rc, result = self.command(*args, "--minimal-evidence", valid)
        self.assertEqual(rc, 0, result)
        self.assertIs(result["conjecture"]["minimality"]["claimed"], False)
        rc, result = self.command(*args, "--minimal", "--minimal-evidence", valid)
        self.assertEqual(rc, 0, result)
        minimality = result["conjecture"]["minimality"]
        self.assertIs(minimality["claimed"], True)
        self.assertEqual(minimality["evidence"], [{"evidence": valid, "scope": clean["scope"], "checked": 3,
                                                   "script_sha256": clean["reproducibility"]["script_sha256"]}])
        md = (self.ws / "conjectures.md").read_text()
        for value in (clean["scope"], clean["reproducibility"]["script_sha256"], valid, "Minimal"):
            self.assertIn(value, md)

    def test_standalone_smaller_bundle_and_legacy_evidence(self):
        self.add()
        run = self.run_cli("falsify", "--forall", "n=range(3)", "--claim", "n < 3", "--scope", "n < 3",
                           "--bundle-dir", "smaller", "--json")
        self.assertEqual(run.returncode, 0, run.stderr)
        log = json.loads(run.stdout)
        legacy = self.clean_smaller()
        del legacy["schema_version"], legacy["reproducibility"]
        args = ("refute", "--id", "C1", "--evidence", self.witness(), "--minimal",
                "--minimal-evidence", "smaller/report.json", "--minimal-evidence", "legacy.json")
        self.log("legacy.json", dict(legacy, checked=True))
        self.rejected(1, *args)
        self.log("legacy.json", legacy)
        rc, result = self.command(*args)
        self.assertEqual(rc, 0, result)
        refs = result["conjecture"]["minimality"]["evidence"]
        self.assertEqual(refs[0], {"evidence": "smaller/report.json", "checked": 3, "scope": "n < 3",
                                   "script_sha256": log["reproducibility"]["script_sha256"],
                                   "snapshot_script": "smaller/script.py"})
        self.assertEqual(refs[1], {"evidence": "legacy.json", "checked": 3, "scope": legacy["scope"]})

    def test_status_promotion_and_refuting_promoted_variant(self):
        self.add()
        for state in ("testing", "parked", "open"):
            rc, result = self.command("status", "--id", "C1", "--state", state, "--note", "reviewed")
            self.assertEqual(rc, 0, result)
            self.assertEqual(result["conjecture"]["note"], "reviewed")
        promote = ("promote", "--id", "C1", "-t", "Test.main")
        self.rejected(1, *promote)
        project = self.ws / "lean"
        project.mkdir()
        fingerprint = "sha256:" + "a" * 64
        lock = project / "qed-lock.json"
        lock.write_text(json.dumps({"version": 1, "targets": {"Test.main": {"fingerprint": fingerprint}}}))
        lock_bytes = lock.read_bytes()
        rc, result = self.command(*promote)
        self.assertEqual(rc, 0, result)
        promoted = result["conjecture"]
        self.assertEqual((promoted["status"], promoted["lock_fingerprint"], promoted["promoted_theorem"]),
                         ("promoted", fingerprint, "Test.main"))
        self.assertTrue(promoted["promoted_at"])
        self.rejected(1, "status", "--id", "C1", "--state", "open")
        rc, result = self.command("refute", "--id", "C1", "--evidence", self.witness())
        self.assertEqual(rc, 0, result)
        self.assertIn("before modifying qed-lock.json", result["warning"])
        entry = json.loads((self.ws / "conjectures.json").read_text())["conjectures"][0]
        self.assertEqual(entry["status"], "refuted")
        for key in ("promoted_theorem", "lock_fingerprint", "promoted_at"):
            self.assertEqual(entry[key], promoted[key])
        self.assertEqual(lock.read_bytes(), lock_bytes)
        self.rejected(1, "status", "--id", "C1", "--state", "open")
        self.rejected(1, *promote)

    def test_literature_baselines(self):
        self.add()
        self.add("child", "--parent", "C1")
        args = ("baseline", "--ref", "Paper v2", "--theorem-label", "Theorem 2", "--hypotheses", "n even",
                "--diff", "allow odd n", "--conjecture", "C1", "--conjecture", "child", "--note", "appendix",
                "--expert-check", "Does parity matter?", "--expert-check", "Check n=1.")
        rc, result = self.command(*args)
        self.assertEqual(rc, 0, result)
        card = result["baseline"]
        self.assertEqual(card, {"id": "B1", "ref": "Paper v2", "theorem_label": "Theorem 2", "hypotheses": "n even",
                                "diff": "allow odd n", "conjectures": ["C1", "child"], "note": "appendix",
                                "expert_checks": ["Does parity matter?", "Check n=1."]})
        self.assertEqual(json.loads((self.ws / "conjectures.json").read_text())["baselines"], [card])
        md = (self.ws / "conjectures.md").read_text().split("## Literature baselines & hypothesis diffs")[1]
        for field in ("ref", "theorem_label", "hypotheses", "diff", "note"):
            self.assertIn(card[field], md)
        for check in card["expert_checks"]:
            self.assertIn("- [ ] " + check, md)
        self.assertIn("C1, child", md)
        self.rejected(2, *args, "--conjecture", "missing")
        for name in ("B1", "a/b", "../bad", ""):
            self.rejected(2, *args, "--id", name)
        for field in ("--ref", "--theorem-label", "--hypotheses"):
            self.rejected(2, *args, field, "   ")
        for options, expected in ((["--id", "survey"], "survey"), ([], "B2"), (["--id", "B7"], "B7"), ([], "B8")):
            self.assertEqual(self.command(*args, *options)[1]["baseline"]["id"], expected)

    def test_parallel_additions_keep_all_variants(self):
        names = [f"C{i}" for i in range(8)]
        with ThreadPoolExecutor(max_workers=4) as pool:
            runs = pool.map(lambda name: self.run_cli("conjecture", "add", "--id", name, "--statement", name), names)
            for run in runs:
                self.assertEqual(run.returncode, 0, run.stderr)
        data = json.loads((self.ws / "conjectures.json").read_text())
        self.assertCountEqual([entry["id"] for entry in data["conjectures"]], names)
        self.assertEqual(self.run_cli("conjecture", "list").stdout, (self.ws / "conjectures.md").read_text())

    def test_init_template_matches_empty_list(self):
        self.ws.rmdir()
        with patch.dict(os.environ, {"QED_LEAN_BASE": str(self.root / "no-cache")}):
            rc, result = cli_json("init", str(self.root))
        self.assertEqual(rc, 0, result)
        template = (ROOT / "templates/workspace/conjectures.md").read_text()
        self.assertEqual((self.ws / "conjectures.md").read_text(), template)
        with contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(cli.main(["conjecture", "list", "--workspace", str(self.ws)]), 0)
        self.assertEqual(output.getvalue(), template)
