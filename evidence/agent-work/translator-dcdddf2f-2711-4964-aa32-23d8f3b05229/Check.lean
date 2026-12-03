import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.List.SignVariations
import Mathlib.Data.List.OfFn

def SeparatingPolynomialForHingeDifference : Prop :=
∀ (d : Nat) (a b : Fin d → Real),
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
    ∃ (c : Nat) (z : Fin c → Real) (ε : Real) (q : Polynomial Real),
      c ≤ s ∧
      StrictMono z ∧
      (∀ i : Fin c, H (z i) = (0 : Real)) ∧
      (ε = (1 : Real) ∨ ε = (-1 : Real)) ∧
      q = Polynomial.C ε *
        Finset.prod (Finset.univ : Finset (Fin c))
          (fun i : Fin c => (Polynomial.X : Polynomial Real) - Polynomial.C (z i)) ∧
      Polynomial.natDegree q = c ∧
      (∀ t : Real, (0 : Real) ≤ Polynomial.eval t q * H t) ∧
      (∀ t : Real, H t ≠ (0 : Real) →
        (0 : Real) < Polynomial.eval t q * H t) ∧
      (0 : Real) < intervalIntegral
        (fun t : Real => Polynomial.eval t q * H t)
        (0 : Real) M MeasureTheory.volume

#check SeparatingPolynomialForHingeDifference
