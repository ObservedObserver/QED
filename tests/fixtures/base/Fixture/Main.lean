import Fixture.Defs

namespace Fixture

theorem sumTo_succ (n : Nat) : sumTo (n + 1) = (n + 1) + sumTo n := rfl

/-- Gauss: 2 * (0 + 1 + ... + n) = n * (n + 1). -/
theorem main (n : Nat) : IsGauss n := by
  unfold IsGauss
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumTo_succ, Nat.mul_add, ih]
    grind

end Fixture
