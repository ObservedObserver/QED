"""`qed paper build` must refuse to typeset claims the audit does not back."""

import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from helpers import LeanCase, main_file, mock_replay, require_tool
from qed import paper
from qed.proc import which

SECTIONS = {
    "00-abstract.tex": "We prove Gauss's formula.\n",
    "10-introduction.tex": "\\section{Introduction}\nA classical identity.\n",
    "30-results.tex": "\\section{Results}\n\\begin{theorem}\\leanref{Fixture.main}\nFor every $n$, $2\\sum_{i\\le n} i = n(n+1)$.\n"
                      "\\end{theorem}\n\\leanstatement{Fixture.main}\n\\begin{proof}Induction on $n$.\\end{proof}\n"
                      "\\begin{remark}Remarks need no marker.\\end{remark}\n",
}


class PaperGate(LeanCase):
    def workspace(self, sections=None, main_text=None) -> Path:
        ws = Path(tempfile.mkdtemp(prefix="ws-", dir=self.tmp)) / ".math-research"
        ws.mkdir()
        self.project({"Fixture/Main.lean": main_text} if main_text else None).rename(ws / "lean")
        sec = ws / "paper" / "sections"
        sec.mkdir(parents=True)
        (ws / "paper" / "meta.json").write_text(json.dumps({"title": "Gauss", "authors": ["Test"], "date": "2026"}))
        for name, text in {**SECTIONS, **(sections or {})}.items():
            (sec / name).write_text(text)
        return ws

    def test_unmarked_theorem_is_refused(self):
        ws = self.workspace({"40-extra.tex": "\\begin{lemma}\nSomething plausible.\n\\end{lemma}\n"})
        r = paper.build(ws, ws / "paper")
        self.assertEqual((r["ok"], r["stage"]), (False, "precheck"))
        self.assertIn("neither", r["problems"][0])

    def test_multiple_markers_on_one_theorem_are_refused(self):
        ws = self.workspace({"40-extra.tex": "\\begin{lemma}\\leanref{Fixture.main}\\unverified\nConflicting.\n\\end{lemma}\n"})
        r = paper.build(ws, ws / "paper")
        self.assertEqual((r["ok"], r["stage"]), (False, "precheck"))
        self.assertIn("exactly one", r["problems"][0])

    def test_todo_markers_are_refused(self):
        ws = self.workspace({"40-extra.tex": "% TODO(qed): write me\n"})
        r = paper.build(ws, ws / "paper")
        self.assertEqual((r["ok"], r["stage"]), (False, "precheck"))

    def test_badge_for_nonexistent_theorem_is_refused(self):
        ws = self.workspace({"40-extra.tex": "\\begin{lemma}\\leanref{Fixture.riemann_hypothesis}\nBig.\n\\end{lemma}\n"})
        r = paper.build(ws, ws / "paper")
        self.assertEqual((r["ok"], r["stage"]), (False, "audit"))

    def test_locked_theorem_must_be_cited(self):
        ws = self.workspace({"30-results.tex": "\\section{Results}\nNothing.\n"})
        r = paper.build(ws, ws / "paper")
        self.assertEqual((r["ok"], r["stage"]), (False, "precheck"))

    def test_failed_audit_blocks_the_paper(self):
        ws = self.workspace(main_text=main_file(proof="  sorry\n"))
        r = paper.build(ws, ws / "paper")
        self.assertEqual((r["ok"], r["stage"]), (False, "audit"))
        self.assertFalse((ws / "paper" / "paper.pdf").exists())

    def test_incomplete_replay_blocks_the_paper(self):
        ws = self.workspace()
        with mock_replay({"Fixture.Main": {"rc": -9, "timed_out": True}}):
            r = paper.build(ws, ws / "paper")
        self.assertEqual((r["ok"], r["stage"], r["audit"]["verdict"]), (False, "audit", "INCOMPLETE"))
        self.assertTrue(any("kernel_replay" in p and "timed out on Fixture.Main" in p for p in r["problems"]))
        self.assertFalse((ws / "paper" / "paper.pdf").exists())

        # Historical reports could declare ACCEPTED after skipping kernel replay.
        saved = ws / "paper" / "audit" / "audit.json"
        report = json.loads(saved.read_text())
        report.update(ok=True, verdict="ACCEPTED")
        next(c for c in report["checks"] if c["id"] == "kernel_replay")["status"] = "skip"
        saved.write_text(json.dumps(report))
        r = paper.build(ws, ws / "paper", reuse_audit=True)
        self.assertEqual((r["ok"], r["stage"]), (False, "audit"))
        self.assertIn("kernel_replay", r["problems"][0])

    def test_weakened_statement_blocks_the_paper(self):
        ws = self.workspace(main_text=main_file(statement="theorem main (n : Nat) (h : False) : IsGauss n", proof="  exact h.elim\n"))
        r = paper.build(ws, ws / "paper")
        self.assertEqual((r["ok"], r["stage"]), (False, "audit"))

    def test_no_audit_reuses_when_only_prose_changes_and_invalidates_on_any_proof_input_change(self):
        ws = self.workspace()
        out = ws / "paper"
        project = ws / "lean"
        expected_stage = "done" if paper._engine() else "latex"
        first = paper.build(ws, out)
        self.assertEqual(first["stage"], expected_stage, first)
        saved = out / "audit" / "audit.json"
        pristine = saved.read_bytes()
        prose = "We give an inductive proof of the identity."
        (out / "sections" / "10-introduction.tex").write_text(prose + "\n")

        def assert_rejected(reason):
            result = paper.build(ws, out, reuse_audit=True)
            self.assertEqual((result["ok"], result["stage"]), (False, "audit"), result)
            self.assertIn(reason, result["problems"][0])
            self.assertIn("rebuild without --no-audit", result["problems"][0])

        with patch.object(paper, "audit_project", side_effect=AssertionError("unexpected fresh audit")):
            reused = paper.build(ws, out, reuse_audit=True)
            self.assertEqual((reused["ok"], reused["stage"]), (expected_stage == "done", expected_stage), reused)
            self.assertIn(prose, Path(reused["tex"]).read_text())
            self.assertEqual(saved.read_bytes(), pristine)

            for name in ("qed-lock.json", "lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"):
                with self.subTest(config=name):
                    path = project / name
                    before = path.read_bytes() if path.exists() else None
                    try:
                        path.write_bytes((before or b"") + b"\n")
                        assert_rejected(name)
                    finally:
                        if before is None:
                            path.unlink()
                        else:
                            path.write_bytes(before)

            for field, value in (("targets_only", True), ("clean", False), ("use_lock", False)):
                with self.subTest(mode=field):
                    report = json.loads(pristine)
                    report["input_digest"]["mode"][field] = value
                    saved.write_text(json.dumps(report))
                    assert_rejected("mode")
            report = json.loads(pristine)
            del report["input_digest"]
            saved.write_text(json.dumps(report))
            assert_rejected("lacks a current input digest")

            saved.write_bytes(pristine)
            source = project / "Fixture" / "Main.lean"
            source.write_bytes(source.read_bytes().replace(b"\n", b"\r\n"))
            assert_rejected("sources")

    def test_verified_workspace_builds_pdf_with_generated_audit(self):
        if not (which("tectonic") or (which("latexmk") and which("xelatex"))):
            if require_tool("QED_REQUIRE_LATEX"):
                self.fail("no Unicode LaTeX engine found, but LaTeX tests are required (QED_REQUIRE_LATEX/QED_STRICT_TESTS)")
            self.skipTest("no Unicode LaTeX engine")
        ws = self.workspace({"40-extra.tex": "% \\leanstatement{Fixture.does_not_exist}\n"
                             "\\begin{proposition}\\unverified\nA generalization we did not formalize.\n\\end{proposition}\n"})
        r = paper.build(ws, ws / "paper")
        self.assertTrue(r["ok"], r)
        self.assertEqual((r["verified_statements"], r["unverified_statements"]), (1, 1))
        self.assertGreater(Path(r["pdf"]).stat().st_size, 10_000)
        tex = Path(r["tex"]).read_text()
        for needle in ("Disclosure", "has not been peer reviewed", "depends on axioms", "def sumTo", "kernel\\_replay", "tikzpicture"):
            self.assertTrue(needle in tex, f"missing from generated TeX: {needle}")
        self.assertNotIn("match\\_1", tex)
        # a LaTeX error is reported with a location instead of a wall of log text
        (ws / "paper" / "sections" / "50-broken.tex").write_text("\\undefinedmacro{x}\n")
        r = paper.build(ws, ws / "paper")
        self.assertEqual((r["ok"], r["stage"]), (False, "latex"))
        self.assertTrue(r["errors"], r.get("raw_tail"))


if __name__ == "__main__":
    unittest.main()
