import Support

/- Internal helpers for CorrectedThirdCycleClassSumNormalization, following the
existing Frobenius degree-four route for the corrected identity in article §7.
There are no numbered proof steps for this specialization. No new prerequisite
or character formula is introduced here. -/
namespace KempThirdCycle

open PowerSeries

lemma linear_inv_coeff_zero (a : ℂ) :
    coeff 0 ((1 - C a * X : PowerSeries ℂ)⁻¹) = 1 := by
  rw [coeff_inv]
  simp

lemma linear_inv_coeff_one (a : ℂ) :
    coeff 1 ((1 - C a * X : PowerSeries ℂ)⁻¹) = a := by
  rw [coeff_inv]
  simp [Finset.Nat.antidiagonal_succ,
    coeff_mul, coeff_C, coeff_X, coeff_one, linear_inv_coeff_zero]

lemma linear_inv_coeff_two (a : ℂ) :
    coeff 2 ((1 - C a * X : PowerSeries ℂ)⁻¹) = a^2 := by
  rw [coeff_inv]
  simp [Finset.Nat.antidiagonal_succ,
    coeff_mul, coeff_C, coeff_X, coeff_one,
    linear_inv_coeff_zero, linear_inv_coeff_one, pow_two]

lemma two_linear_inv_coeff_zero (a b : ℂ) :
    coeff 0 ((1 - C a * X : PowerSeries ℂ)⁻¹ * (1 - C b * X)⁻¹) = 1 := by
  simp [coeff_mul, linear_inv_coeff_zero]

lemma two_linear_inv_coeff_one (a b : ℂ) :
    coeff 1 ((1 - C a * X : PowerSeries ℂ)⁻¹ * (1 - C b * X)⁻¹) = a+b := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ,
    linear_inv_coeff_zero, linear_inv_coeff_one, add_comm]

lemma two_linear_inv_coeff_two (a b : ℂ) :
    coeff 2 ((1 - C a * X : PowerSeries ℂ)⁻¹ * (1 - C b * X)⁻¹) =
      a^2 + a*b + b^2 := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ,
    linear_inv_coeff_zero, linear_inv_coeff_one, linear_inv_coeff_two]
  ring

/-- Move the degree-two factor to the right before taking any coefficients. -/
lemma rowUnit_eq_shift (L r : ℂ) : rowUnit L r =
    1 - C (3*L) *
      ((1 - C (L-r-1) * X : PowerSeries ℂ)⁻¹ *
        (1 - C (2-r) * X)⁻¹) * X^2 := by
  unfold rowUnit
  ring

lemma rowUnit_coeff_zero (L r : ℂ) : coeff 0 (rowUnit L r) = 1 := by
  rw [rowUnit_eq_shift]
  simp

lemma rowUnit_coeff_one (L r : ℂ) : coeff 1 (rowUnit L r) = 0 := by
  rw [rowUnit_eq_shift]
  simp [coeff_mul_X_pow', coeff_one]

lemma rowUnit_coeff_two (L r : ℂ) : coeff 2 (rowUnit L r) = -3*L := by
  rw [rowUnit_eq_shift]
  rw [map_sub, coeff_mul_X_pow']
  norm_num only [coeff_one]
  rw [coeff_C_mul, two_linear_inv_coeff_zero]
  simp only [ite_false, ite_true]
  ring

lemma rowUnit_coeff_three (L r : ℂ) :
    coeff 3 (rowUnit L r) = -3*L*((L-r-1)+(2-r)) := by
  rw [rowUnit_eq_shift]
  rw [map_sub, coeff_mul_X_pow']
  norm_num only [coeff_one]
  rw [coeff_C_mul, two_linear_inv_coeff_one]
  simp only [ite_false, ite_true]
  ring

lemma rowUnit_coeff_four (L r : ℂ) :
    coeff 4 (rowUnit L r) =
      -3*L*((L-r-1)^2+(L-r-1)*(2-r)+(2-r)^2) := by
  rw [rowUnit_eq_shift]
  rw [map_sub, coeff_mul_X_pow']
  norm_num only [coeff_one]
  rw [coeff_C_mul, two_linear_inv_coeff_two]
  simp only [ite_false, ite_true]
  ring

end KempThirdCycle

#print axioms KempThirdCycle.linear_inv_coeff_zero
#print axioms KempThirdCycle.linear_inv_coeff_one
#print axioms KempThirdCycle.linear_inv_coeff_two
#print axioms KempThirdCycle.two_linear_inv_coeff_zero
#print axioms KempThirdCycle.two_linear_inv_coeff_one
#print axioms KempThirdCycle.two_linear_inv_coeff_two
#print axioms KempThirdCycle.rowUnit_eq_shift
#print axioms KempThirdCycle.rowUnit_coeff_zero
#print axioms KempThirdCycle.rowUnit_coeff_one
#print axioms KempThirdCycle.rowUnit_coeff_two
#print axioms KempThirdCycle.rowUnit_coeff_three
#print axioms KempThirdCycle.rowUnit_coeff_four
