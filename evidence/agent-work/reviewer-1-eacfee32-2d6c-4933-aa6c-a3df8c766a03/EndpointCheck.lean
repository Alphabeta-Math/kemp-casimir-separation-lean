import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range

-- Statement elaboration only; no proof or proof-step review.
def reviewedEndpoint : Prop :=
  ∀ (x y : Real) (n : Nat), (x + y) ^ n =
    Finset.sum (Finset.range (n + 1))
      (fun k : Nat => (Nat.choose n k : Real) * x ^ k * y ^ (n - k))

#check reviewedEndpoint
#check (pow_zero : ∀ a : Real, a ^ (0 : Nat) = 1)
#check Finset.mem_range
#check Nat.choose
