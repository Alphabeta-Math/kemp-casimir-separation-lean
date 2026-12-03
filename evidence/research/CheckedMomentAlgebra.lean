import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.List.SignVariations
import Mathlib.Tactic

open MeasureTheory
open scoped Interval

namespace KempMoment

theorem power_sums_translate
    (binomial : ∀ (x y : Real) (n : Nat), (x + y) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : Real) * x ^ k * y ^ (n - k))
    {d : Nat} (a b : Fin d → Real) (C : Real) (m : Nat)
    (he : ∀ r, r ≤ m → (∑ i : Fin d, a i ^ r) = ∑ i : Fin d, b i ^ r) :
    (∑ i : Fin d, (a i + C) ^ m) = ∑ i : Fin d, (b i + C) ^ m := by
  simp_rw [binomial]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  have h := he r (by have := Finset.mem_range.mp hr; omega)
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, h]

theorem prefix_variations_translate {d : Nat} (a b : Fin d → Real) (C : Real) :
    (List.ofFn (fun j : Fin (d + 1) =>
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), (a i + C)) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), (b i + C)))).signVariations =
    (List.ofFn (fun j : Fin (d + 1) =>
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), a i) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), b i))).signVariations := by
  apply congrArg List.signVariations
  apply congrArg List.ofFn
  funext j
  simp only [Finset.sum_add_distrib]
  ring

theorem integral_eval_mul_eq_zero (H : Real → Real) (hH : Continuous H)
    (q : Polynomial Real) (s : Nat) (hq : q.natDegree ≤ s) (M : Real)
    (hz : ∀ r, r ≤ s → (∫ t in (0 : Real)..M, t ^ r * H t) = 0) :
    (∫ t in (0 : Real)..M, q.eval t * H t) = 0 := by
  have heq : (fun t : Real => q.eval t * H t) =
      (fun t : Real => ∑ r ∈ Finset.range (q.natDegree + 1), q.coeff r * (t ^ r * H t)) := by
    funext t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [heq, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro r hr
    rw [intervalIntegral.integral_const_mul, hz r (by have := Finset.mem_range.mp hr; omega), mul_zero]
  · intro r _
    exact (by fun_prop : Continuous (fun t : Real => q.coeff r * (t ^ r * H t))).intervalIntegrable 0 M

#print axioms power_sums_translate
#print axioms prefix_variations_translate
#print axioms integral_eval_mul_eq_zero

end KempMoment
