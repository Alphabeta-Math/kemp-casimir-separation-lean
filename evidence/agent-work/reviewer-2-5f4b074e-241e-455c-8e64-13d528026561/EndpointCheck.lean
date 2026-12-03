import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum

#check (∀ (x y : Real) (n : Nat),
  (x + y) ^ n = Finset.sum (Finset.range (n + 1))
    (fun k : Nat => (Nat.choose n k : Real) * x ^ k * y ^ (n - k)) : Prop)
