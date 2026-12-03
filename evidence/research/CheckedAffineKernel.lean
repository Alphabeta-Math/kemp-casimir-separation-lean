import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace KempDraft

/-- Local algebraic kernel of Proposition 1's two-sample step.
This helper is not a formalization of the full conjecture. -/
theorem crossing_indices {j k : ℕ} {t u A B : ℝ}
    (htu : u < t)
    (hleft : (j : ℝ) * t - (k : ℝ) * t < A - B)
    (hright : A - B < (j : ℝ) * u - (k : ℝ) * u) : j < k := by
  by_contra h
  have hkj : k ≤ j := Nat.le_of_not_gt h
  have hkjR : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
  have hprod : 0 ≤ ((j : ℝ) - (k : ℝ)) * (t - u) :=
    mul_nonneg (sub_nonneg.mpr hkjR) (sub_nonneg.mpr htu.le)
  nlinarith

#print axioms crossing_indices
end KempDraft
