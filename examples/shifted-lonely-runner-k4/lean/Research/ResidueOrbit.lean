import Research.Gate

namespace Research

/-- Equality of two residues after independently allowing reversal. -/
def SameSignedResidue {p : ℕ} (a b : ZMod p) : Prop :=
  a = b ∨ a = -b

/-- A residue template gives an orbit under nonzero scaling, reversal, and reindexing. -/
def SignedResidueOrbit {n : ℕ} (p : ℕ) (v template : Fin n → ZMod p) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∃ a : ZMod p, a ≠ 0 ∧ ∀ i, SameSignedResidue (v (e i)) (a * template i)

/-- Ratios of the exceptional nonzero triple templates. -/
def TripleExceptionalRatio (r : ℕ) : Prop := r = 1 ∨ r = 2 ∨ r = 4

end Research
