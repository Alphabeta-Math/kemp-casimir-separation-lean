import Mathlib.Data.List.SignVariations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

def ReviewedEndpoint : Prop :=
(∀ (M x : Real) (r : Nat),
  (0 : Real) ≤ x → x ≤ M →
  intervalIntegral (fun t : Real => t ^ r * Max.max (x - t) (0 : Real))
      (0 : Real) M MeasureTheory.volume =
    x ^ (r + 2) / ((((r + 1 : Nat) : Real)) * (((r + 2 : Nat) : Real)))) ∧
(∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b → a ≠ b →
  Finset.sum (Finset.univ : Finset (Fin d)) a =
    Finset.sum (Finset.univ : Finset (Fin d)) b →
  let P : (Fin d → Real) → Nat → Real := fun v m =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i : Fin d => v i ^ m)
  let s : Nat := List.signVariations
    (List.ofFn (fun j : Fin (d + 1) =>
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) a -
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) b))
  let H : Real → Real := fun t =>
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (a i - t) (0 : Real)) -
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (b i - t) (0 : Real))
  ∀ (M : Real),
    (∀ i : Fin d, (0 : Real) ≤ a i ∧ (0 : Real) ≤ b i) →
    (∀ i : Fin d, a i ≤ M ∧ b i ≤ M) →
    (∃ i : Fin d, a i = M ∨ b i = M) →
    (∀ m : Nat, 2 ≤ m → m ≤ s + 2 → P a m = P b m) →
    ∀ r : Nat, r ≤ s →
      intervalIntegral (fun t : Real => t ^ r * H t)
          (0 : Real) M MeasureTheory.volume =
        (P a (r + 2) - P b (r + 2)) /
          ((((r + 1 : Nat) : Real)) * (((r + 2 : Nat) : Real))) ∧
      (P a (r + 2) - P b (r + 2)) /
          ((((r + 1 : Nat) : Real)) * (((r + 2 : Nat) : Real))) = (0 : Real))

#print ReviewedEndpoint
