import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import Mathlib.Data.List.SignVariations
import Proofs.UnitIntervalPowerIntegral

set_option maxHeartbeats 2000000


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


end KempDraft

namespace KempHingeSum
open MeasureTheory
open scoped Interval

theorem hinge_sum_integral {d : Nat} (c : Fin d → Real) (r : Nat) (M : Real)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ M) :
    (∫ t in (0 : Real)..M, t ^ r * (∑ i : Fin d, max (c i - t) 0)) =
      (∑ i : Fin d, c i ^ (r + 2)) /
        (((r + 1 : Nat) : Real) * ((r + 2 : Nat) : Real)) := by
  have hfun : (fun t : Real => t ^ r * (∑ i : Fin d, max (c i - t) 0)) =
      (fun t : Real => ∑ i : Fin d, t ^ r * max (c i - t) 0) := by
    funext t
    exact Finset.mul_sum _ _ _
  rw [hfun, intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      KempDraft.hinge_power_integral r (hc i).1 (hc i).2
  · intro i _
    exact (by fun_prop : Continuous (fun t : Real => t ^ r * max (c i - t) 0)).intervalIntegrable 0 M
end KempHingeSum

theorem HingeMomentIntegralIdentity : (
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
) :=
(by
  constructor
  · intro M x r hx hxM
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      KempDraft.hinge_power_integral r hx hxM
  · intro d a b ha hb hab hsum P s H M hnn hle hmax hmom r hr
    have hiA : IntervalIntegrable
        (fun t : Real => t ^ r * (∑ i : Fin d, max (a i - t) 0))
        MeasureTheory.volume 0 M :=
      (by fun_prop : Continuous (fun t : Real => t ^ r *
        (∑ i : Fin d, max (a i - t) 0))).intervalIntegrable 0 M
    have hiB : IntervalIntegrable
        (fun t : Real => t ^ r * (∑ i : Fin d, max (b i - t) 0))
        MeasureTheory.volume 0 M :=
      (by fun_prop : Continuous (fun t : Real => t ^ r *
        (∑ i : Fin d, max (b i - t) 0))).intervalIntegrable 0 M
    constructor
    · change (intervalIntegral (fun t : Real => t ^ r *
          ((∑ i : Fin d, max (a i - t) 0) - (∑ i : Fin d, max (b i - t) 0)))
          0 M MeasureTheory.volume) = _
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub hiA hiB,
        KempHingeSum.hinge_sum_integral a r M (fun i => ⟨(hnn i).1, (hle i).1⟩),
        KempHingeSum.hinge_sum_integral b r M (fun i => ⟨(hnn i).2, (hle i).2⟩),
        ← sub_div]
    · rw [hmom (r + 2) (by omega) (by omega)]
      simp)
