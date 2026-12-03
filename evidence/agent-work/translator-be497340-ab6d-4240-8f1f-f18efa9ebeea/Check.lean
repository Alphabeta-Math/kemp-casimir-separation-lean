import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

axiom OppositeSamplesMaximizerOrdering :
∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b →
  let A : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) a
  let B : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) b
  let F_a : Real → Real := fun x =>
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (a i - x) (0 : Real))
  let F_b : Real → Real := fun x =>
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (b i - x) (0 : Real))
  let H : Real → Real := fun x => F_a x - F_b x
  ∀ (t u : Real), u < t → ∀ (j k : Fin (d + 1)),
    (0 < H t → H u < 0 →
      A j - (Fin.val j : Real) * t = F_a t →
      B k - (Fin.val k : Real) * u = F_b u →
      0 < A j - B j ∧ A k - B k < 0 ∧ j < k) ∧
    (H t < 0 → 0 < H u →
      B j - (Fin.val j : Real) * t = F_b t →
      A k - (Fin.val k : Real) * u = F_a u →
      A j - B j < 0 ∧ 0 < A k - B k ∧ j < k)

#check OppositeSamplesMaximizerOrdering
