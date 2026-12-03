import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic

theorem RealBinomialTheorem :
    ∀ (x y : Real) (n : Nat),
      (x + y) ^ n = Finset.sum (Finset.range (n + 1))
        (fun k : Nat => (Nat.choose n k : Real) * x ^ k * y ^ (n - k)) := by
  intro x y n
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  ac_rfl

example (a : Real) : a ^ (0 : Nat) = 1 := pow_zero a
#print axioms RealBinomialTheorem
