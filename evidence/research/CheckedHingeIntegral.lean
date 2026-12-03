import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory
open scoped Interval

namespace KempDraft

/-- The elementary positive-part moment identity used in the English proof. -/
theorem hinge_power_integral (r : ℕ) {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    (∫ t in (0 : ℝ)..M, t ^ r * max (x - t) 0) =
      x ^ (r + 2) / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
  have hc : Continuous (fun t : ℝ => t ^ r * max (x - t) 0) := by fun_prop
  have hzero : (∫ t in x..M, t ^ r * max (x - t) 0) = 0 := by
    have heq : (∫ t in x..M, t ^ r * max (x - t) 0) = ∫ _t in x..M, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hxM] at ht
      change t ^ r * max (x - t) 0 = 0
      rw [max_eq_right (sub_nonpos.mpr ht.1), mul_zero]
    simpa using heq
  have hleft : (∫ t in (0 : ℝ)..x, t ^ r * max (x - t) 0) =
      ∫ t in (0 : ℝ)..x, (x * t ^ r - t ^ (r + 1)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    change t ^ r * max (x - t) 0 = x * t ^ r - t ^ (r + 1)
    rw [max_eq_left (sub_nonneg.mpr ht.2), pow_succ]
    ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (a := 0) (b := x))
      (hc.intervalIntegrable (μ := volume) (a := x) (b := M))
  rw [hzero, add_zero, hleft] at hsplit
  have hi1 : IntervalIntegrable (fun t : ℝ => x * t ^ r) volume 0 x :=
    (by fun_prop : Continuous (fun t : ℝ => x * t ^ r)).intervalIntegrable 0 x
  have hi2 : IntervalIntegrable (fun t : ℝ => t ^ (r + 1)) volume 0 x :=
    (by fun_prop : Continuous (fun t : ℝ => t ^ (r + 1))).intervalIntegrable 0 x
  rw [← hsplit, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero r), zero_pow (Nat.succ_ne_zero (r + 1)),
    sub_zero, Nat.cast_add, Nat.cast_one]
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
  have hpow : x * x ^ (r + 1) = x ^ (r + 2) := by
    rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]
    ring
  have heq : (r : ℝ) + 1 + 1 = (r : ℝ) + 2 := by ring
  rw [heq]
  field_simp
  nlinarith [hpow]

#print axioms hinge_power_integral
end KempDraft
