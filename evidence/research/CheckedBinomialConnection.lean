import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum

theorem CheckedBinomialConnection : ∀ (x y : Real) (n : Nat), (x + y) ^ n = Finset.sum (Finset.range (n + 1)) (fun k : Nat => (Nat.choose n k : Real) * x ^ k * y ^ (n - k)) :=
by
  intro x y n
  simpa only [mul_assoc, mul_left_comm, mul_comm] using (add_pow x y n)

#print axioms CheckedBinomialConnection
