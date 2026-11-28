"""Offline tests for `qed search` (local index) and `qed lit` (Atom parsing, source grep)."""

import json
import tempfile
import unittest
from pathlib import Path

from test_tools import qed
from qed import lit

FAKE = '''/-- doc -/
theorem top_level (n : ℕ) : n = n := rfl

namespace Finset

@[simp]
theorem sum_range_succ_fake (f : ℕ → ℕ) (n : ℕ) :
    ∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n := by
  sorry

protected lemma card_le (s : Finset α) : s.card ≤ s.card := le_rfl

end Finset

def _root_.Nat.helper : ℕ := 0
'''

ATOM = '''<?xml version="1.0"?><feed xmlns="http://www.w3.org/2005/Atom">
<entry><id>http://arxiv.org/abs/2609.40324v2</id><title>Cogentic:
  Multi-Agent Orchestration</title><summary> An   abstract. </summary><published>2026-09-30T00:00:00Z</published>
<author><name>A. Author</name></author><category term="cs.AI"/></entry></feed>'''


class LocalIndex(unittest.TestCase):
    def test_index_and_ranked_search(self):
        with tempfile.TemporaryDirectory() as d:
            base = Path(d) / "base"
            src = base / ".lake/packages/mathlib/Mathlib/Algebra"
            src.mkdir(parents=True)
            (src / "Fake.lean").write_text(FAKE)
            (base / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": "abcdef1234567890"}]}))
            env = {"QED_LEAN_BASE": str(base), "QED_HOME": str(Path(d) / "home")}
            rc, out, err = qed("search", "sum", "range", "succ", "--json", env=env)
            self.assertEqual(rc, 0, out + err)
            r = json.loads(out)["results"][0]
            self.assertEqual((r["name"], r["module"], r["kind"]), ("Finset.sum_range_succ_fake", "Mathlib.Algebra.Fake", "theorem"))
            self.assertIn("range (n + 1)", r["signature"])
            self.assertNotIn("sorry", r["signature"])
            names = {x["name"] for x in json.loads(qed("search", "e", "--limit", "50", "--json", env=env)[1])["results"]}
            self.assertEqual(names, {"top_level", "Finset.sum_range_succ_fake", "Finset.card_le", "Nat.helper"})
            rc, out, _ = qed("search", "no_such_lemma_anywhere", "--json", env=env)
            self.assertEqual(rc, 1)

    def test_missing_mathlib_is_reported(self):
        with tempfile.TemporaryDirectory() as d:
            rc, out, _ = qed("search", "anything", env={"QED_LEAN_BASE": d, "QED_HOME": d})
            self.assertEqual(rc, 1)
            self.assertIn("qed setup", out)


class Lit(unittest.TestCase):
    def test_atom_parsing(self):
        e = lit._entries(ATOM.encode())[0]
        self.assertEqual(e["id"], "2609.40324v2")
        self.assertEqual(e["title"], "Cogentic: Multi-Agent Orchestration")
        self.assertEqual((e["abstract"], e["authors"], e["published"]), ("An abstract.", ["A. Author"], "2026-09-30"))

    def test_source_grep_gives_context(self):
        files = {"main.tex": "\n".join(f"line {i}" for i in range(30)).replace("line 12", "\\begin{lemma} Kite")}
        hits = lit.grep(files, r"begin\{lemma\}", context=2)
        self.assertEqual(len(hits), 1)
        self.assertEqual(hits[0]["line"], 13)
        self.assertIn("line 10", hits[0]["excerpt"])
        self.assertIn("line 14", hits[0]["excerpt"])


if __name__ == "__main__":
    unittest.main()
