import Proofs.FrobeniusSingleCycleFormula
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/- Internal support for FirstDifferingChargeEqualsFirstDifferingShiftedMoment.
This keeps the coordinator's §4 formal first-coefficient route. The article
uses log/exp without numbered steps. We instead compare formal logarithmic
derivatives and use the differential coefficient recurrence, avoiding a
new formal-logarithm infrastructure. These are algebraic finite coefficient
statements, not an analytic approximation or an assumed charge bridge.

The lemmas below are generic over a characteristic-zero field, so they apply
over the article's rational coefficient field and after extension to Complex.
No statement or prerequisite ID is changed. The independent z+i factors
still have to be connected to the explicit product by the remaining helpers.
The faulty Kemp (5.23) expansion is not used.
-/
namespace KempMomentBridge
open scoped BigOperators

section Binomial
variable {K ι : Type*} [CommRing K] [Fintype ι]

noncomputable def moment (a : ι → K) (r : ℕ) : K := ∑ i, a i ^ r

lemma shifted_power_difference (x c : K) (r : ℕ) :
    (x+c)^r-x^r =
      ∑ j ∈ Finset.range r, x^j*c^(r-j)*(r.choose j : K) := by
  rw [add_pow, Finset.sum_range_succ]
  simp

lemma shifted_moment_difference (a : ι → K) (c : K) (r : ℕ) :
    (∑ i, ((a i+c)^r-a i^r)) =
      ∑ j ∈ Finset.range r, moment a j * c^(r-j)*(r.choose j : K) := by
  simp_rw [shifted_power_difference]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [moment, Finset.sum_mul]

lemma shifted_moment_difference_eq (a b : ι → K) (c : K) {m r : ℕ}
    (hm : ∀ j, j < m → moment a j = moment b j) (hr : r ≤ m) :
    (∑ i, ((a i+c)^r-a i^r)) = (∑ i, ((b i+c)^r-b i^r)) := by
  rw [shifted_moment_difference, shifted_moment_difference]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hm j (lt_of_lt_of_le (Finset.mem_range.mp hj) hr)]

lemma shifted_moment_first_difference (a b : ι → K) (c : K) (m : ℕ)
    (hm : ∀ j, j < m → moment a j = moment b j) :
    (∑ i, ((a i+c)^(m+1)-a i^(m+1))) -
      (∑ i, ((b i+c)^(m+1)-b i^(m+1))) =
        (m+1 : K)*c*(moment a m-moment b m) := by
  rw [shifted_moment_difference, shifted_moment_difference,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hs : (∑ j ∈ Finset.range m,
      moment a j*c^(m+1-j)*((m+1).choose j : K)) =
      ∑ j ∈ Finset.range m,
        moment b j*c^(m+1-j)*((m+1).choose j : K) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hm j (Finset.mem_range.mp hj)]
  rw [hs]
  simp only [Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right,
    Nat.cast_add, Nat.cast_one]
  ring

end Binomial

section Recurrence
variable {K : Type*} [Field K]
open PowerSeries

/-- Coefficients of a product depend only on the indicated finite prefixes. -/
lemma coeff_mul_eq_of_prefix (f g u v : PowerSeries K) (n : ℕ)
    (hfg : ∀ j, j ≤ n → coeff j f = coeff j g)
    (huv : ∀ j, j ≤ n → coeff j u = coeff j v) :
    coeff n (f*u) = coeff n (g*v) := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hfg p.1 (by omega), huv p.2 (by omega)]

/-- Multiplication by a series with constant coefficient one preserves a first
nonzero coefficient. No hypothesis that this coefficient is nonzero is needed. -/
lemma coeff_mul_first (q h : PowerSeries K) (N : ℕ)
    (hq : constantCoeff q = 1) (hh : ∀ j, j < N → coeff j h = 0) :
    coeff N (q*h) = coeff N h := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (0,N)]
  · simp [coeff_zero_eq_constantCoeff, hq]
  · intro p hp hne
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hlt : p.2 < N := by
      by_contra h
      have he : p = (0,N) := Prod.ext (by omega) (by omega)
      exact hne he
    rw [hh p.2 hlt, mul_zero]
  · intro hnot
    exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp))).elim

lemma coeff_mul_vanish (q h : PowerSeries K) {N : ℕ}
    (hh : ∀ j, j ≤ N → coeff j h = 0) : coeff N (q*h) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hh p.2 (by omega), mul_zero]

variable [CharZero K]

/-- Algebraic substitute for the English proof's exponentiation step: a
normalized series satisfying f'=f*L is determined to degree m by L below m. -/
lemma differential_prefix (f g Lf Lg : PowerSeries K) (m : ℕ)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hdf : derivative f = f*Lf) (hdg : derivative g = g*Lg)
    (hL : ∀ j, j < m → coeff j Lf = coeff j Lg) :
    ∀ j, j ≤ m → coeff j f = coeff j g := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    cases j with
    | zero => simp only [coeff_zero_eq_constantCoeff, hf, hg]
    | succ n =>
      have hfg : ∀ r, r ≤ n → coeff r f = coeff r g := by
        intro r hr
        exact ih r (by omega) (by omega)
      have hLL : ∀ r, r ≤ n → coeff r Lf = coeff r Lg := by
        intro r hr
        exact hL r (by omega)
      have he : coeff (n+1) f * ((n+1 : ℕ) : K) =
          coeff (n+1) g * ((n+1 : ℕ) : K) := by
        rw [Nat.cast_add, Nat.cast_one, ← coeff_derivative, ← coeff_derivative, hdf, hdg]
        exact coeff_mul_eq_of_prefix f g Lf Lg n hfg hLL
      have hn : ((n+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact mul_right_cancel₀ hn he

/-- At the first new degree, the logarithmic-derivative difference is divided
by m+1. This is the exact finite-coefficient content of log/exp in §4. -/
lemma differential_first_difference (f g Lf Lg : PowerSeries K) (m : ℕ)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hdf : derivative f = f*Lf) (hdg : derivative g = g*Lg)
    (hL : ∀ j, j < m → coeff j Lf = coeff j Lg) :
    (coeff (m+1) f-coeff (m+1) g)*((m+1 : ℕ) : K) =
      coeff m Lf-coeff m Lg := by
  have hfg := differential_prefix f g Lf Lg m hf hg hdf hdg hL
  have hh : ∀ j, j < m → coeff j (Lf-Lg) = 0 := by
    intro j hj
    simp only [map_sub, hL j hj, sub_self]
  have hzero : ∀ j, j ≤ m → coeff j (f-g) = 0 := by
    intro j hj
    simp only [map_sub, hfg j hj, sub_self]
  have hid : f*Lf-g*Lg = f*(Lf-Lg)+Lg*(f-g) := by ring
  calc
    _ = coeff m (derivative f)-coeff m (derivative g) := by
      rw [coeff_derivative, coeff_derivative, Nat.cast_add, Nat.cast_one]
      ring
    _ = coeff m (f*Lf-g*Lg) := by rw [hdf, hdg, map_sub]
    _ = coeff m (f*(Lf-Lg))+coeff m (Lg*(f-g)) := by rw [hid, map_add]
    _ = _ := by rw [coeff_mul_first f (Lf-Lg) m hf hh,
      coeff_mul_vanish Lg (f-g) hzero, add_zero, map_sub]

lemma differential_first_difference_div (f g Lf Lg : PowerSeries K) (m : ℕ)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hdf : derivative f = f*Lf) (hdg : derivative g = g*Lg)
    (hL : ∀ j, j < m → coeff j Lf = coeff j Lg) :
    coeff (m+1) f-coeff (m+1) g =
      (coeff m Lf-coeff m Lg)/((m+1 : ℕ) : K) := by
  apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero m)).mpr
  exact differential_first_difference f g Lf Lg m hf hg hdf hdg hL

end Recurrence

/- Shared interfaces for the remaining product and Laurent calculations.
These definitions fix w=X and one-based padded row indices. They are not
hypotheses identifying a new charge parameter with an actual class sum. -/
section Products
variable {K : Type*} [Field K]
open PowerSeries

noncomputable def linearFactor (c : K) : PowerSeries K := 1-C c*X

noncomputable def rowRatio {d : ℕ} (a : Fin d → K) (c : K) : PowerSeries K :=
  ∏ i, linearFactor (a i+c)*(linearFactor (a i))⁻¹

noncomputable def paddingRatio (d : ℕ) (c : K) : PowerSeries K :=
  ∏ i : Fin d,
    (1+C ((i.val+1 : ℕ) : K)*X) *
      (1+C (((i.val+1 : ℕ) : K)-c)*X)⁻¹

noncomputable def normalizedRatio {d : ℕ} (a : Fin d → K) (c : K) : PowerSeries K :=
  rowRatio a c * paddingRatio d c

/-- The partition-dependent logarithmic derivative prescribed by §4. -/
noncomputable def rowLogDerivative {d : ℕ} (a : Fin d → K) (c : K) : PowerSeries K :=
  mk fun n => -(∑ i, ((a i+c)^(n+1)-a i^(n+1)))

/-- The independent padded denominator contribution to the logarithmic derivative. -/
noncomputable def paddingLogDerivative (d : ℕ) (c : K) : PowerSeries K :=
  mk fun n => ∑ i : Fin d,
    ((c-((i.val+1 : ℕ) : K))^(n+1)-(-((i.val+1 : ℕ) : K))^(n+1))

noncomputable def fallingFactorSeries (k : ℕ) : PowerSeries K :=
  ∏ h ∈ Finset.range k, linearFactor (h : K)

@[simp] lemma constantCoeff_linearFactor (c : K) : constantCoeff (linearFactor c) = 1 := by
  simp [linearFactor]

@[simp] lemma constantCoeff_rowRatio {d : ℕ} (a : Fin d → K) (c : K) :
    constantCoeff (rowRatio a c) = 1 := by simp [rowRatio]

@[simp] lemma constantCoeff_paddingRatio (d : ℕ) (c : K) :
    constantCoeff (paddingRatio (K := K) d c) = 1 := by simp [paddingRatio]

@[simp] lemma constantCoeff_normalizedRatio {d : ℕ} (a : Fin d → K) (c : K) :
    constantCoeff (normalizedRatio a c) = 1 := by simp [normalizedRatio]

@[simp] lemma constantCoeff_fallingFactorSeries (k : ℕ) :
    constantCoeff (fallingFactorSeries (K := K) k) = 1 := by simp [fallingFactorSeries]

@[simp] lemma coeff_rowLogDerivative {d : ℕ} (a : Fin d → K) (c : K) (n : ℕ) :
    coeff n (rowLogDerivative a c) = -(∑ i, ((a i+c)^(n+1)-a i^(n+1))) := by
  simp [rowLogDerivative, coeff_mk]

@[simp] lemma coeff_paddingLogDerivative (d : ℕ) (c : K) (n : ℕ) :
    coeff n (paddingLogDerivative (K := K) d c) =
      ∑ i : Fin d, ((c-((i.val+1 : ℕ) : K))^(n+1)-(-((i.val+1 : ℕ) : K))^(n+1)) := by
  simp [paddingLogDerivative, coeff_mk]

end Products
end KempMomentBridge

namespace KempMomentBridge
open scoped BigOperators

noncomputable abbrev laurentZ : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1
noncomputable abbrev embedSeries : PowerSeries ℂ →+* LaurentSeries ℂ :=
  HahnSeries.ofPowerSeries ℤ ℂ

lemma embedSeries_inv_of_constant_one (f : PowerSeries ℂ)
    (hf : PowerSeries.constantCoeff f = 1) :
    embedSeries f⁻¹ = (embedSeries f)⁻¹ := by
  have h : embedSeries f * embedSeries f⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel f (by rw [hf]; exact one_ne_zero), map_one]
  exact eq_inv_of_mul_eq_one_right h

lemma laurentZ_ne_zero : laurentZ ≠ 0 := by
  simpa only [map_zero, sub_zero] using KempFrobenius.paddingZ_sub_ne_zero 0

lemma laurentZ_mul_X : laurentZ * embedSeries PowerSeries.X = 1 := by
  simp [laurentZ, embedSeries, HahnSeries.single_mul_single]

lemma laurentZ_mul_linearFactor (c : ℂ) :
    laurentZ * embedSeries (linearFactor c) = laurentZ - HahnSeries.C c := by
  simp only [linearFactor, map_sub, map_one, map_mul, HahnSeries.ofPowerSeries_C]
  calc
    _ = laurentZ - HahnSeries.C c * (laurentZ * embedSeries PowerSeries.X) := by ring
    _ = _ := by rw [laurentZ_mul_X, mul_one]

lemma embedSeries_linearFactor (c : ℂ) :
    embedSeries (linearFactor c) = (laurentZ - HahnSeries.C c) / laurentZ := by
  apply (eq_div_iff laurentZ_ne_zero).mpr
  rw [mul_comm, laurentZ_mul_linearFactor]

lemma embedSeries_linear_quotient (b c : ℂ) :
    embedSeries (linearFactor b * (linearFactor c)⁻¹) =
      (laurentZ - HahnSeries.C b) / (laurentZ - HahnSeries.C c) := by
  rw [map_mul, embedSeries_inv_of_constant_one _ (constantCoeff_linearFactor c),
    embedSeries_linearFactor, embedSeries_linearFactor]
  field_simp [laurentZ_ne_zero, KempFrobenius.paddingZ_sub_ne_zero c]

lemma embedSeries_rowRatio {d : ℕ} (a : Fin d → ℂ) (c : ℂ) :
    embedSeries (rowRatio a c) =
      ∏ i, (laurentZ - HahnSeries.C (a i + c)) / (laurentZ - HahnSeries.C (a i)) := by
  simp only [rowRatio, map_prod, embedSeries_linear_quotient]

lemma embedSeries_paddingRatio (d : ℕ) (c : ℂ) :
    embedSeries (paddingRatio d c) =
      ∏ i : Fin d, (laurentZ + HahnSeries.C ((i.val+1 : ℕ) : ℂ)) /
        (laurentZ + HahnSeries.C (((i.val+1 : ℕ) : ℂ)-c)) := by
  have hid (b : ℂ) : (1 + PowerSeries.C b * PowerSeries.X) = linearFactor (-b) := by
    simp [linearFactor]
  simp only [paddingRatio, hid, map_prod, embedSeries_linear_quotient,
    map_neg, sub_neg_eq_add]

end KempMomentBridge

namespace KempMomentBridge
open scoped BigOperators

/-- The normalized power series is exactly the original Laurent quotient.
No bound on d relative to k and no distinctness hypothesis is needed. -/
lemma originalF_ratio_eq_embed {d : ℕ} (a : Fin d → ℂ) (c : ℂ) :
    let F : LaurentSeries ℂ → LaurentSeries ℂ := fun x =>
      ∏ i : Fin d, (x - HahnSeries.C (a i)) /
        (x + HahnSeries.C ((i.val+1 : ℕ) : ℂ))
    F (laurentZ - HahnSeries.C c) / F laurentZ =
      embedSeries (normalizedRatio a c) := by
  dsimp only
  simp only [normalizedRatio, map_mul, embedSeries_rowRatio,
    embedSeries_paddingRatio, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  generalize (a i) = b
  generalize (((i.val+1 : ℕ) : ℂ)) = e
  have hs := KempFrobenius.paddingZ_sub_ne_zero b
  have hp := KempFrobenius.paddingZ_add_ne_zero e
  have hc := KempFrobenius.paddingZ_add_ne_zero (e-c)
  have he : laurentZ + HahnSeries.C (e-c) =
      laurentZ - HahnSeries.C c + HahnSeries.C e := by
    simp only [map_sub]
    ring
  rw [he] at hc ⊢
  simp only [map_add]
  field_simp [hs, hp, hc]
  ring

lemma fallingFactor_laurent (k : ℕ) :
    (∏ h ∈ Finset.range k, (laurentZ - HahnSeries.C (h : ℂ))) =
      laurentZ ^ k * embedSeries (fallingFactorSeries (K := ℂ) k) := by
  induction k with
  | zero => simp [fallingFactorSeries]
  | succ k ih =>
    have hstep : fallingFactorSeries (K := ℂ) (k+1) =
        fallingFactorSeries k * linearFactor (k : ℂ) := by
      simp only [fallingFactorSeries, Finset.prod_range_succ]
    rw [Finset.prod_range_succ, ih, hstep, map_mul, pow_succ,
      ← laurentZ_mul_linearFactor]
    ring

/-- Exact Laurent identity before extraction of coefficient +1. -/
lemma originalF_eq_shifted_embed {d : ℕ} (a : Fin d → ℂ) (k : ℕ) :
    let z : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1
    let F : LaurentSeries ℂ → LaurentSeries ℂ := fun x =>
      ∏ i : Fin d, (x - HahnSeries.C (a i)) /
        (x + HahnSeries.C ((i.val+1 : ℕ) : ℂ))
    (∏ h ∈ Finset.range k, (z - HahnSeries.C (h : ℂ))) *
        F (z-HahnSeries.C (k : ℂ)) / F z =
      laurentZ^k * embedSeries (fallingFactorSeries k * normalizedRatio a (k : ℂ)) := by
  dsimp only
  rw [mul_div_assoc, originalF_ratio_eq_embed, fallingFactor_laurent, map_mul, mul_assoc]

lemma coeff_shifted_embed (f : PowerSeries ℂ) (k : ℕ) :
    (laurentZ^k * embedSeries f).coeff 1 = PowerSeries.coeff (k+1) f := by
  rw [laurentZ, HahnSeries.single_pow, one_pow, HahnSeries.coeff_single_mul, one_mul]
  have he : (1 : ℤ) - k • (-1 : ℤ) = ((k+1 : ℕ) : ℤ) := by
    simp
    omega
  rw [he]
  exact LaurentSeries.coeff_coe_powerSeries f (k+1)

/-- Section 4, Proposition 3: the residue convention is exponent +1 for
z=single(-1,1). This identifies the actual Frobenius expression with the
shared normalized series, rather than assuming a character-moment bridge. -/
lemma originalF_coefficient_eq_powerSeries {d : ℕ} (a : Fin d → ℂ) (k : ℕ) :
    let z : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1
    let F : LaurentSeries ℂ → LaurentSeries ℂ := fun x =>
      ∏ i : Fin d, (x - HahnSeries.C (a i)) /
        (x + HahnSeries.C ((i.val+1 : ℕ) : ℂ))
    ((∏ h ∈ Finset.range k, (z - HahnSeries.C (h : ℂ))) *
        F (z-HahnSeries.C (k : ℂ)) / F z).coeff 1 =
      PowerSeries.coeff (k+1) (fallingFactorSeries k * normalizedRatio a (k : ℂ)) := by
  dsimp only
  rw [originalF_eq_shifted_embed, coeff_shifted_embed]

/-- Direct use of the registered Frobenius supplier: the charge remains the
trace of the actual cycle-class sum on the complex Specht module. -/
lemma actualCharge_eq_normalizedCoefficient {n : ℕ} (lam : Nat.Partition n) (d k : ℕ)
    (hd : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    let S := TauCeti.spechtModuleℂ lam
    let a : Fin d → ℂ := fun i =>
      ((YoungDiagram.ofPartition lam).rowLen i.val : ℂ)-((i.val+1 : ℕ) : ℂ)
    (LinearMap.trace ℂ S
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {k}),
        FDRep.ρ S σ) / (Module.finrank ℂ S : ℂ)) =
      -((1 : ℂ)/(k : ℂ)^2) *
        PowerSeries.coeff (k+1) (fallingFactorSeries k * normalizedRatio a (k : ℂ)) := by
  have h := FrobeniusSingleCycleFormula n lam d hd k hk hkn
  dsimp only at h ⊢
  rw [h, originalF_coefficient_eq_powerSeries]

end KempMomentBridge

#print axioms KempMomentBridge.embedSeries_inv_of_constant_one
#print axioms KempMomentBridge.laurentZ_ne_zero
#print axioms KempMomentBridge.laurentZ_mul_X
#print axioms KempMomentBridge.laurentZ_mul_linearFactor
#print axioms KempMomentBridge.embedSeries_linearFactor
#print axioms KempMomentBridge.embedSeries_linear_quotient
#print axioms KempMomentBridge.embedSeries_rowRatio
#print axioms KempMomentBridge.embedSeries_paddingRatio
#print axioms KempMomentBridge.originalF_ratio_eq_embed
#print axioms KempMomentBridge.fallingFactor_laurent
#print axioms KempMomentBridge.originalF_eq_shifted_embed
#print axioms KempMomentBridge.coeff_shifted_embed
#print axioms KempMomentBridge.originalF_coefficient_eq_powerSeries
#print axioms KempMomentBridge.actualCharge_eq_normalizedCoefficient
#print axioms FrobeniusSingleCycleFormula
