import Mathlib.Data.List.SignVariations
import Mathlib.Data.List.OfFn
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Statement elaboration only; this does not supply a proof of Proposition 1.
def VariationContraction : Prop :=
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
    let H : Real → Real := fun t =>
      Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (a i - t) (0 : Real)) -
      Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (b i - t) (0 : Real))
    let s : Nat :=
      List.signVariations (List.ofFn (fun j : Fin (d + 1) => A j - B j))
    ∀ (samples : List Real),
      List.Pairwise (fun x y : Real => x < y) samples →
      List.signVariations (List.map H samples) ≤ s

#check VariationContraction
