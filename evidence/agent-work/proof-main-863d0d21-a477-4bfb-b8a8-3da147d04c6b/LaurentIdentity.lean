import Support

open scoped BigOperators
namespace KempThirdCycle

/- Internal algebra for CorrectedThirdCycleClassSumNormalization, retaining the
existing FrobeniusSingleCycleFormula route. This is the exact w = z⁻¹ change of
variable, not a character theorem or a coefficient calculation. The article's
§7 correction is unnumbered; no numbered Alphabeta proof steps apply here.
The paired factors are simplified together so the linear term cancels.
No new prerequisite, padding assumption, or representation-theoretic hypothesis
is introduced. Definitions threeExpression, rowUnit, rowUnitProduct and
fallingUnit come unchanged from the supplied Support.lean. -/

noncomputable def linearUnit (c : ℂ) : PowerSeries ℂ :=
  1 - PowerSeries.C c * PowerSeries.X

lemma linearUnit_constantCoeff (c : ℂ) :
    PowerSeries.constantCoeff (linearUnit c) = 1 := by
  simp [linearUnit]

lemma linearUnit_isUnit (c : ℂ) : IsUnit (linearUnit c) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, linearUnit_constantCoeff]
  exact isUnit_one

lemma coe_inv_of_constantCoeff_ne_zero (P : PowerSeries ℂ)
    (hP : PowerSeries.constantCoeff P ≠ 0) :
    ((P⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) = (P : LaurentSeries ℂ)⁻¹ := by
  have hm : (P : LaurentSeries ℂ) * ((P⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) = 1 := by
    rw [← PowerSeries.coe_mul, PowerSeries.mul_inv_cancel P hP, PowerSeries.coe_one]
  exact eq_inv_of_mul_eq_one_right hm

lemma coe_linearUnit_ne_zero (c : ℂ) :
    (linearUnit c : LaurentSeries ℂ) ≠ 0 := by
  intro h
  have hp : linearUnit c = 0 := HahnSeries.ofPowerSeries_injective (h.trans PowerSeries.coe_zero.symm)
  have hc := congrArg PowerSeries.constantCoeff hp
  simp [linearUnit] at hc

lemma coe_linearUnit_inv (c : ℂ) :
    (((linearUnit c)⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) =
      (linearUnit c : LaurentSeries ℂ)⁻¹ :=
  coe_inv_of_constantCoeff_ne_zero _ (by rw [linearUnit_constantCoeff]; exact one_ne_zero)

noncomputable def changeZ : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1
noncomputable def changeW : LaurentSeries ℂ := (PowerSeries.X : PowerSeries ℂ)

lemma changeZ_mul_changeW : changeZ * changeW = 1 := by
  simp [changeZ, changeW, HahnSeries.single_mul_single]

lemma changeZ_ne_zero : changeZ ≠ 0 := by
  intro h
  have hh := changeZ_mul_changeW
  rw [h, zero_mul] at hh
  exact zero_ne_one hh

lemma factor_linear (c : ℂ) :
    changeZ - HahnSeries.C c = changeZ * (linearUnit c : LaurentSeries ℂ) := by
  simp only [linearUnit, PowerSeries.coe_sub, PowerSeries.coe_one,
    PowerSeries.coe_mul, PowerSeries.coe_C]
  change changeZ - HahnSeries.C c = changeZ * (1 - HahnSeries.C c * changeW)
  calc
    _ = changeZ - HahnSeries.C c * (changeZ * changeW) := by rw [changeZ_mul_changeW, mul_one]
    _ = _ := by ring

lemma quotient_linear (a b : ℂ) :
    (changeZ - HahnSeries.C a) / (changeZ - HahnSeries.C b) =
      (linearUnit a : LaurentSeries ℂ) / (linearUnit b : LaurentSeries ℂ) := by
  rw [factor_linear, factor_linear, mul_div_mul_left _ _ changeZ_ne_zero]

lemma rowUnit_as_quotient (L r : ℂ) :
    (rowUnit L r : LaurentSeries ℂ) =
      ((linearUnit (L-r+2) : LaurentSeries ℂ) * (linearUnit (-r-1) : LaurentSeries ℂ)) /
      ((linearUnit (L-r-1) : LaurentSeries ℂ) * (linearUnit (2-r) : LaurentSeries ℂ)) := by
  have hA := coe_linearUnit_ne_zero (L-r-1)
  have hB := coe_linearUnit_ne_zero (2-r)
  simp only [rowUnit, PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul,
    PowerSeries.coe_pow, PowerSeries.coe_C]
  change 1 - HahnSeries.C (3*L) * changeW^2 *
    (((linearUnit (L-r-1))⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) *
    (((linearUnit (2-r))⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) = _
  rw [coe_linearUnit_inv, coe_linearUnit_inv]
  apply (eq_div_iff (mul_ne_zero hA hB)).mpr
  field_simp
  simp only [linearUnit, PowerSeries.coe_sub, PowerSeries.coe_one,
    PowerSeries.coe_mul, PowerSeries.coe_C]
  simp only [map_sub, map_add, map_mul, map_ofNat, map_one, map_neg]
  change _ = (1 - (HahnSeries.C L - HahnSeries.C r + 2) * changeW) *
    (1 - (-HahnSeries.C r - 1) * changeW)
  dsimp only [changeW]
  ring

lemma paired_row (L r : ℂ) :
    ((changeZ - HahnSeries.C 3 - HahnSeries.C (L-r-1)) /
      (changeZ - HahnSeries.C 3 + HahnSeries.C (r+1))) /
    ((changeZ - HahnSeries.C (L-r-1)) / (changeZ + HahnSeries.C (r+1))) =
      (rowUnit L r : LaurentSeries ℂ) := by
  have hn : changeZ - HahnSeries.C 3 - HahnSeries.C (L-r-1) =
      changeZ - HahnSeries.C (L-r+2) := by
    simp only [map_sub, map_add, map_ofNat, map_one]
    ring
  have hd : changeZ - HahnSeries.C 3 + HahnSeries.C (r+1) =
      changeZ - HahnSeries.C (2-r) := by
    simp only [map_sub, map_add, map_ofNat, map_one]
    ring
  have hu : changeZ + HahnSeries.C (r+1) =
      changeZ - HahnSeries.C (-r-1) := by
    simp only [map_sub, map_neg, map_one, map_add]
    ring
  rw [hn, hd, hu, quotient_linear, quotient_linear, rowUnit_as_quotient]
  rw [div_div_div_eq, mul_comm (linearUnit (2-r) : LaurentSeries ℂ)]

lemma falling_as_powerSeries :
    (∏ h ∈ Finset.range 3, (changeZ - HahnSeries.C (h : ℂ))) =
      (HahnSeries.single (-3 : ℤ) 1 : LaurentSeries ℂ) *
        (fallingUnit : LaurentSeries ℂ) := by
  have hz3 : changeZ^3 = (HahnSeries.single (-3 : ℤ) 1 : LaurentSeries ℂ) := by
    norm_num [changeZ, HahnSeries.single_pow]
  norm_num [Finset.prod_range_succ]
  change changeZ * (changeZ - HahnSeries.C 1) * (changeZ - HahnSeries.C 2) = _
  rw [factor_linear, factor_linear]
  rw [← hz3]
  simp only [linearUnit, fallingUnit, PowerSeries.coe_sub, PowerSeries.coe_add,
    PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_pow]
  simp only [map_ofNat, map_one]
  ring

lemma threeExpression_as_powerSeries (μ : YoungDiagram) (d : ℕ) :
    threeExpression μ d =
      (HahnSeries.single (-3 : ℤ) (1 : ℂ) : LaurentSeries ℂ) *
        ((fallingUnit * rowUnitProduct μ d : PowerSeries ℂ) : LaurentSeries ℂ) := by
  classical
  let A : Fin d → LaurentSeries ℂ := fun i =>
    (changeZ - HahnSeries.C 3 - HahnSeries.C ((μ.rowLen i : ℂ) - ((i.val+1 : ℕ) : ℂ))) /
    (changeZ - HahnSeries.C 3 + HahnSeries.C ((i.val+1 : ℕ) : ℂ))
  let B : Fin d → LaurentSeries ℂ := fun i =>
    (changeZ - HahnSeries.C ((μ.rowLen i : ℂ) - ((i.val+1 : ℕ) : ℂ))) /
    (changeZ + HahnSeries.C ((i.val+1 : ℕ) : ℂ))
  have hr (i : Fin d) : A i / B i =
      (rowUnit (μ.rowLen i : ℂ) (i.val : ℂ) : LaurentSeries ℂ) := by
    dsimp only [A, B]
    have he : (μ.rowLen i : ℂ) - ((i.val+1 : ℕ) : ℂ) =
        (μ.rowLen i : ℂ) - (i.val : ℂ) - 1 := by push_cast; ring
    rw [he]
    simpa only [Nat.cast_add, Nat.cast_one] using paired_row (μ.rowLen i : ℂ) (i.val : ℂ)
  change (∏ h ∈ Finset.range 3, (changeZ - HahnSeries.C (h : ℂ))) *
    (∏ i, A i) / (∏ i, B i) = _
  rw [mul_div_assoc, ← Finset.prod_div_distrib]
  simp_rw [hr]
  rw [falling_as_powerSeries, PowerSeries.coe_mul, mul_assoc]
  simp only [rowUnitProduct, map_prod]

/-- Adapter for the independent degree-four calculation. -/
lemma threeExpression_coefficient_as_powerSeries (μ : YoungDiagram) (d : ℕ) :
    (threeExpression μ d).coeff (1 : ℤ) =
      PowerSeries.coeff 4 (fallingUnit * rowUnitProduct μ d) := by
  rw [threeExpression_as_powerSeries]
  exact shifted_powerSeries_coefficient _

end KempThirdCycle

#print axioms KempThirdCycle.coe_inv_of_constantCoeff_ne_zero
#print axioms KempThirdCycle.linearUnit_isUnit
#print axioms KempThirdCycle.paired_row
#print axioms KempThirdCycle.threeExpression_as_powerSeries


#print axioms KempThirdCycle.threeExpression_coefficient_as_powerSeries
