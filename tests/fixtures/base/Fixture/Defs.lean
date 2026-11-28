namespace Fixture

/-- 0 + 1 + ... + n -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

/-- Gauss's formula for a given n. The target statement is phrased through this
definition so that tests can attack the *definition* instead of the theorem. -/
def IsGauss (n : Nat) : Prop := 2 * sumTo n = n * (n + 1)

end Fixture
