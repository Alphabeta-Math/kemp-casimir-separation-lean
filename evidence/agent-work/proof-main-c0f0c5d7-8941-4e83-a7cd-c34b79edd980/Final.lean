import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Proofs.FrobeniusSingleCycleFormula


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



/- Local completion of the product/logarithmic-derivative connection in
Proposition 3, §4 (no numbered source steps). The finite product rule and
geometric inverse replace the source's formal logarithm, preserving its
partition-dependent versus padding decomposition. -/
namespace KempMomentBridge
open scoped BigOperators
open PowerSeries
section ProductDerivative
variable {K : Type*} [Field K]

lemma linearFactor_mul_inv (x : K) :
    linearFactor x * (linearFactor x)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp

lemma coeff_inv_linearFactor (x : K) (n : ℕ) :
    coeff n ((linearFactor x)⁻¹) = x^n := by
  induction n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n ih =>
    have he := congrArg (coeff (n+1)) (linearFactor_mul_inv x)
    have hr : linearFactor x * (linearFactor x)⁻¹ =
        (linearFactor x)⁻¹ - C x * ((linearFactor x)⁻¹ * X) := by
      unfold linearFactor
      ring
    rw [hr, map_sub, coeff_C_mul, coeff_succ_mul_X, ih] at he
    simp only [coeff_one, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      ↓reduceIte] at he
    rw [sub_eq_zero] at he
    rw [he, pow_succ]
    ring

lemma coeff_linear_log (x : K) (n : ℕ) :
    coeff n (C x * (linearFactor x)⁻¹) = x^(n+1) := by
  rw [coeff_C_mul, coeff_inv_linearFactor, pow_succ]
  ring

lemma derivative_linearFactor (x : K) :
    derivative (linearFactor x) = - C x := by
  simp [linearFactor]

lemma derivative_linearFactor_log (x : K) :
    derivative (linearFactor x) =
      linearFactor x * (-C x * (linearFactor x)⁻¹) := by
  rw [derivative_linearFactor]
  calc
    -C x = -C x * (linearFactor x * (linearFactor x)⁻¹) := by
      rw [linearFactor_mul_inv, mul_one]
    _ = _ := by ring

lemma derivative_inverse_linearFactor (x : K) :
    derivative ((linearFactor x)⁻¹) =
      (linearFactor x)⁻¹ * (C x * (linearFactor x)⁻¹) := by
  rw [derivative_inv', derivative_linearFactor]
  ring

lemma derivative_linear_quotient (x y : K) :
    derivative (linearFactor x * (linearFactor y)⁻¹) =
      (linearFactor x * (linearFactor y)⁻¹) *
        (C y * (linearFactor y)⁻¹ - C x * (linearFactor x)⁻¹) := by
  rw [derivative.leibniz, derivative_linearFactor_log, derivative_inverse_linearFactor]
  ring

lemma derivative_finite_product {ι : Type*} (s : Finset ι)
    (f L : ι → PowerSeries K)
    (hf : ∀ i ∈ s, derivative (f i) = f i * L i) :
    derivative (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, derivative.leibniz,
      hf i (Finset.mem_insert_self i s), ih (by
        intro j hj
        exact hf j (Finset.mem_insert_of_mem hj))]
    ring

lemma rowLogDerivative_eq_sum {d : ℕ} (a : Fin d → K) (c : K) :
    rowLogDerivative a c = ∑ i,
      (C (a i) * (linearFactor (a i))⁻¹ -
       C (a i+c) * (linearFactor (a i+c))⁻¹) := by
  ext n
  simp only [coeff_rowLogDerivative, map_sum, map_sub, coeff_linear_log,
    Finset.sum_sub_distrib]
  ring

lemma derivative_rowRatio {d : ℕ} (a : Fin d → K) (c : K) :
    derivative (rowRatio a c) = rowRatio a c * rowLogDerivative a c := by
  rw [rowRatio, rowLogDerivative_eq_sum]
  exact derivative_finite_product Finset.univ _ _ (by
    intro i hi
    exact derivative_linear_quotient (a i+c) (a i))

lemma paddingRatio_eq_product (d : ℕ) (c : K) :
    paddingRatio (K := K) d c = ∏ i : Fin d,
      linearFactor (-((i.val+1 : ℕ) : K)) *
        (linearFactor (c-((i.val+1 : ℕ) : K)))⁻¹ := by
  unfold paddingRatio
  apply Finset.prod_congr rfl
  intro i hi
  have h1 : (1+C ((i.val+1 : ℕ) : K)*X : PowerSeries K) =
      linearFactor (-((i.val+1 : ℕ) : K)) := by
    simp only [linearFactor, map_neg]
    ring
  have h2 : (1+C (((i.val+1 : ℕ) : K)-c)*X : PowerSeries K) =
      linearFactor (c-((i.val+1 : ℕ) : K)) := by
    simp only [linearFactor, map_sub]
    ring
  rw [h1, h2]

lemma paddingLogDerivative_eq_sum (d : ℕ) (c : K) :
    paddingLogDerivative (K := K) d c = ∑ i : Fin d,
      (C (c-((i.val+1 : ℕ) : K)) *
        (linearFactor (c-((i.val+1 : ℕ) : K)))⁻¹ -
       C (-((i.val+1 : ℕ) : K)) *
        (linearFactor (-((i.val+1 : ℕ) : K)))⁻¹) := by
  ext n
  simp only [coeff_paddingLogDerivative, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_sub, coeff_linear_log, coeff_linear_log]

lemma derivative_paddingRatio (d : ℕ) (c : K) :
    derivative (paddingRatio (K := K) d c) =
      paddingRatio (K := K) d c * paddingLogDerivative d c := by
  rw [paddingRatio_eq_product, paddingLogDerivative_eq_sum]
  exact derivative_finite_product Finset.univ _ _ (by
    intro i hi
    exact derivative_linear_quotient _ _)

/-- Exact, unconditional product connection for the shared normalized ratio.
Only a field is needed; no characteristic-zero or nonempty-index hypothesis. -/
lemma derivative_normalizedRatio {d : ℕ} (a : Fin d → K) (c : K) :
    derivative (normalizedRatio a c) =
      normalizedRatio a c * (rowLogDerivative a c + paddingLogDerivative d c) := by
  rw [normalizedRatio, derivative.leibniz, derivative_rowRatio, derivative_paddingRatio]
  ring

end ProductDerivative
end KempMomentBridge


/- Local part of FirstDifferingChargeEqualsFirstDifferingShiftedMoment.
Article §4, Proposition 3, has no numbered proof steps. These finite
coefficient lemmas emulate its log/exp comparison by the differential
recurrence already proved in the shared support. No convergence is used.

IMPORTANT: hda and hdb below are retained product differential identities.
This file does not prove them. Final integration must supply the proved
identities for the explicit normalizedRatio products, then connect the
power-series coefficient to the actual Frobenius supplier's Laurent series.
-/
namespace KempMomentBridge
open scoped BigOperators
open PowerSeries

section FirstCoefficient
variable {K : Type*} [Field K] {d : ℕ}

/-- The padded denominator cancels in the logarithmic-derivative prefix. -/
lemma logDerivative_prefix_eq (a b : Fin d → K) (c : K) {m : ℕ}
    (hm : ∀ r, r < m → moment a r = moment b r) :
    ∀ j, j < m →
      coeff j (rowLogDerivative a c + paddingLogDerivative d c) =
        coeff j (rowLogDerivative b c + paddingLogDerivative d c) := by
  intro j hj
  simp only [map_add, coeff_rowLogDerivative]
  rw [shifted_moment_difference_eq a b c hm (by omega : j+1 ≤ m)]

/-- Exact first differing coefficient of the logarithmic derivatives. -/
lemma logDerivative_first_difference (a b : Fin d → K) (c : K) (m : ℕ)
    (hm : ∀ r, r < m → moment a r = moment b r) :
    coeff m (rowLogDerivative a c + paddingLogDerivative d c) -
        coeff m (rowLogDerivative b c + paddingLogDerivative d c) =
      -((m+1 : ℕ) : K)*c*(moment a m-moment b m) := by
  simp only [map_add, coeff_rowLogDerivative]
  have hs := shifted_moment_first_difference a b c m hm
  simp only [Nat.cast_add, Nat.cast_one]
  linear_combination -hs

variable [CharZero K]

/-- Conditional only on the two explicit product differential identities;
the lower-moment cancellation and recurrence comparison are discharged. -/
lemma normalizedRatio_coeff_comparison (a b : Fin d → K) (c : K) (m : ℕ)
    (hm : ∀ r, r < m → moment a r = moment b r)
    (hda : derivative (normalizedRatio a c) =
      normalizedRatio a c * (rowLogDerivative a c + paddingLogDerivative d c))
    (hdb : derivative (normalizedRatio b c) =
      normalizedRatio b c * (rowLogDerivative b c + paddingLogDerivative d c)) :
    (∀ j, j ≤ m → coeff j (normalizedRatio a c - normalizedRatio b c) = 0) ∧
      coeff (m+1) (normalizedRatio a c - normalizedRatio b c) =
        -c*(moment a m-moment b m) := by
  have hL := logDerivative_prefix_eq a b c hm
  have hp := differential_prefix (normalizedRatio a c) (normalizedRatio b c)
    (rowLogDerivative a c + paddingLogDerivative d c)
    (rowLogDerivative b c + paddingLogDerivative d c) m
    (constantCoeff_normalizedRatio a c) (constantCoeff_normalizedRatio b c)
    hda hdb hL
  constructor
  · intro j hj
    rw [map_sub, hp j hj, sub_self]
  · rw [map_sub, differential_first_difference_div
      (normalizedRatio a c) (normalizedRatio b c)
      (rowLogDerivative a c + paddingLogDerivative d c)
      (rowLogDerivative b c + paddingLogDerivative d c) m
      (constantCoeff_normalizedRatio a c) (constantCoeff_normalizedRatio b c)
      hda hdb hL, logDerivative_first_difference a b c m hm]
    have hne : ((m+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    apply (div_eq_iff hne).mpr
    ring

/-- Multiplication by the falling-factor polynomial preserves the prefix and
first new coefficient. The polynomial is kept symbolic during convolution. -/
lemma fallingFactor_coeff_comparison (a b : Fin d → K) (c : K) (k m : ℕ)
    (hm : ∀ r, r < m → moment a r = moment b r)
    (hda : derivative (normalizedRatio a c) =
      normalizedRatio a c * (rowLogDerivative a c + paddingLogDerivative d c))
    (hdb : derivative (normalizedRatio b c) =
      normalizedRatio b c * (rowLogDerivative b c + paddingLogDerivative d c)) :
    (∀ j, j ≤ m → coeff j (fallingFactorSeries k *
      (normalizedRatio a c - normalizedRatio b c)) = 0) ∧
      coeff (m+1) (fallingFactorSeries k *
        (normalizedRatio a c - normalizedRatio b c)) =
          -c*(moment a m-moment b m) := by
  obtain ⟨hp, hf⟩ := normalizedRatio_coeff_comparison a b c m hm hda hdb
  constructor
  · intro j hj
    exact coeff_mul_vanish (fallingFactorSeries k)
      (normalizedRatio a c - normalizedRatio b c) (fun r hr => hp r (hr.trans hj))
  · rw [coeff_mul_first (fallingFactorSeries k)
      (normalizedRatio a c - normalizedRatio b c) (m+1)
      (constantCoeff_fallingFactorSeries k) (fun j hj => hp j (by omega)), hf]

/-- Usable lower-charge index specialization. hda/hdb remain explicit. -/
lemma fallingFactor_lower_index (a b : Fin d → K) (k m : ℕ)
    (_hk : 2 ≤ k) (hkm : k < m)
    (hm : ∀ r, r < m → moment a r = moment b r)
    (hda : derivative (normalizedRatio a (k : K)) =
      normalizedRatio a (k : K) *
        (rowLogDerivative a (k : K) + paddingLogDerivative d (k : K)))
    (hdb : derivative (normalizedRatio b (k : K)) =
      normalizedRatio b (k : K) *
        (rowLogDerivative b (k : K) + paddingLogDerivative d (k : K))) :
    coeff (k+1) (fallingFactorSeries k *
      (normalizedRatio a (k : K) - normalizedRatio b (k : K))) = 0 := by
  exact (fallingFactor_coeff_comparison a b (k : K) k m hm hda hdb).1
    (k+1) (by omega)

/-- Usable first-differing charge index specialization. -/
lemma fallingFactor_first_index (a b : Fin d → K) (m : ℕ)
    (hm : ∀ r, r < m → moment a r = moment b r)
    (hda : derivative (normalizedRatio a (m : K)) =
      normalizedRatio a (m : K) *
        (rowLogDerivative a (m : K) + paddingLogDerivative d (m : K)))
    (hdb : derivative (normalizedRatio b (m : K)) =
      normalizedRatio b (m : K) *
        (rowLogDerivative b (m : K) + paddingLogDerivative d (m : K))) :
    coeff (m+1) (fallingFactorSeries m *
      (normalizedRatio a (m : K) - normalizedRatio b (m : K))) =
        -(m : K)*(moment a m-moment b m) := by
  exact (fallingFactor_coeff_comparison a b (m : K) m m hm hda hdb).2

end FirstCoefficient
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


end KempMomentBridge




/- Final cast/actual-charge assembly for Proposition 3, §4. There are no
numbered steps in its English proof. The two coefficient differences remain
explicit premises: this lemma alone is not the endpoint proof. The supplier
is the registered actual Frobenius theorem, never a charge parameter. -/
namespace KempMomentBridge
open scoped BigOperators

noncomputable def realRows {n : ℕ} (lam : n.Partition) (d : ℕ) : Fin d → ℝ :=
  fun i => ((YoungDiagram.ofPartition lam).rowLen i : ℝ) - ((i.val+1 : ℕ) : ℝ)

noncomputable def complexRows {n : ℕ} (lam : n.Partition) (d : ℕ) : Fin d → ℂ :=
  fun i => ((YoungDiagram.ofPartition lam).rowLen i : ℂ) - ((i.val+1 : ℕ) : ℂ)

lemma ofReal_row {n d : ℕ} (lam : n.Partition) (i : Fin d) :
    Complex.ofReal (realRows lam d i) = complexRows lam d i := by
  simp [realRows, complexRows]

lemma ofReal_moment {ι : Type*} [Fintype ι] (a : ι → ℝ) (r : ℕ) :
    Complex.ofReal (moment a r) = moment (fun i => Complex.ofReal (a i)) r := by
  simp [moment]

lemma ofReal_rows_moment {n d : ℕ} (lam : n.Partition) (r : ℕ) :
    Complex.ofReal (moment (realRows lam d) r) = moment (complexRows lam d) r := by
  rw [ofReal_moment]
  simp only [ofReal_row]

lemma complex_moment_prefix {n d m : ℕ} (lam mu : n.Partition)
    (h : ∀ r, r < m → moment (realRows lam d) r = moment (realRows mu d) r) :
    ∀ r, r < m → moment (complexRows lam d) r = moment (complexRows mu d) r := by
  intro r hr
  rw [← ofReal_rows_moment, ← ofReal_rows_moment, h r hr]

/-- Exactly the Laurent coefficient in the registered Frobenius endpoint. -/
noncomputable def frobeniusCoefficient {d : ℕ} (a : Fin d → ℂ) (k : ℕ) : ℂ :=
  let z : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1
  let F : LaurentSeries ℂ → LaurentSeries ℂ := fun x =>
    ∏ i, (x-HahnSeries.C (a i)) /
      (x+HahnSeries.C ((i.val+1 : ℕ) : ℂ))
  ((∏ h ∈ Finset.range k, (z-HahnSeries.C (h : ℂ))) *
    F (z-HahnSeries.C (k : ℂ)) / F z).coeff 1

/-- The actual trace-normalized class sum, not an independent charge variable. -/
noncomputable def actualCharge {n : ℕ} (lam : n.Partition) (k : ℕ) : ℂ :=
  let S := TauCeti.spechtModuleℂ lam
  let cycleClass : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter
    (fun σ => σ.cycleType = ({k} : Multiset ℕ))
  let T : Module.End ℂ S := ∑ σ ∈ cycleClass, FDRep.ρ S σ
  LinearMap.trace ℂ S T / (Module.finrank ℂ S : ℂ)

lemma actualCharge_frobenius {n d : ℕ} (lam : n.Partition)
    (hd : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    actualCharge lam k = -(1/(k : ℂ)^2) *
      frobeniusCoefficient (complexRows lam d) k := by
  exact FrobeniusSingleCycleFormula n lam d hd k hk hkn

lemma actualCharge_difference {n d : ℕ} (lam mu : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (hmu : (YoungDiagram.ofPartition mu).colLen 0 ≤ d)
    {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    actualCharge lam k - actualCharge mu k = -(1/(k : ℂ)^2) *
      (frobeniusCoefficient (complexRows lam d) k -
        frobeniusCoefficient (complexRows mu d) k) := by
  rw [actualCharge_frobenius lam hlam hk hkn,
    actualCharge_frobenius mu hmu hk hkn, mul_sub]

lemma ofReal_moment_quotient {n d : ℕ} (lam mu : n.Partition) (m : ℕ) :
    Complex.ofReal ((moment (realRows lam d) m - moment (realRows mu d) m) /
      (m : ℝ)) =
    (moment (complexRows lam d) m - moment (complexRows mu d) m)/(m : ℂ) := by
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast,
    ofReal_rows_moment]

/-- This is conditional only on the two still-needed Laurent coefficient
calculations. In both premises the lower Complex moments are supplied by
explicit casts of the endpoint's Real hypotheses. -/
theorem assemble_of_laurent_differences
    (n : ℕ) (lam mu : n.Partition) (d : ℕ)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (hmu : (YoungDiagram.ofPartition mu).colLen 0 ≤ d)
    (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hprefix : ∀ r, r < m → moment (realRows lam d) r = moment (realRows mu d) r)
    (hne : moment (realRows lam d) m ≠ moment (realRows mu d) m)
    (hbelow : (∀ r, r < m → moment (complexRows lam d) r = moment (complexRows mu d) r) →
      ∀ k, 2 ≤ k → k < m →
        frobeniusCoefficient (complexRows lam d) k -
          frobeniusCoefficient (complexRows mu d) k = 0)
    (hat : (∀ r, r < m → moment (complexRows lam d) r = moment (complexRows mu d) r) →
      frobeniusCoefficient (complexRows lam d) m -
        frobeniusCoefficient (complexRows mu d) m =
      -(m : ℂ)*(moment (complexRows lam d) m - moment (complexRows mu d) m)) :
    (∀ k, 2 ≤ k → k < m → actualCharge lam k = actualCharge mu k) ∧
    actualCharge lam m - actualCharge mu m =
      Complex.ofReal ((moment (realRows lam d) m - moment (realRows mu d) m)/(m : ℝ)) ∧
    actualCharge lam m - actualCharge mu m ≠ 0 := by
  have hp := complex_moment_prefix lam mu hprefix
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hdiff : actualCharge lam m - actualCharge mu m =
      Complex.ofReal ((moment (realRows lam d) m - moment (realRows mu d) m)/(m : ℝ)) := by
    rw [actualCharge_difference lam mu hlam hmu hm hmn, hat hp,
      ofReal_moment_quotient]
    field_simp
  refine ⟨?_, hdiff, ?_⟩
  · intro k hk hkm
    apply sub_eq_zero.mp
    rw [actualCharge_difference lam mu hlam hmu hk (by omega), hbelow hp k hk hkm,
      mul_zero]
  · rw [hdiff]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr hne) hmR)

end KempMomentBridge


namespace KempMomentBridge
/-- Conditional adapter to the exact reviewed endpoint. The two premises are
pure coefficient calculations on the existing shared moment data. They must
be filled by the other helpers before this becomes an endpoint proof. -/
theorem reviewed_endpoint_of_laurent_differences
    (hbelow : ∀ {d : ℕ} (a b : Fin d → ℂ) (m : ℕ),
      (∀ r, r < m → moment a r = moment b r) →
      ∀ k, 2 ≤ k → k < m →
        frobeniusCoefficient a k - frobeniusCoefficient b k = 0)
    (hat : ∀ {d : ℕ} (a b : Fin d → ℂ) (m : ℕ),
      (∀ r, r < m → moment a r = moment b r) →
        frobeniusCoefficient a m - frobeniusCoefficient b m =
          -(m : ℂ)*(moment a m-moment b m)) :
(∀ (n : Nat) (lam mu : Nat.Partition n) (d : Nat),
  YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0 ≤ d →
  YoungDiagram.colLen (YoungDiagram.ofPartition mu) 0 ≤ d →
  let a : Fin d → Real := fun i =>
    (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
      ((Fin.val i + 1 : Nat) : Real)
  let b : Fin d → Real := fun i =>
    (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real) -
      ((Fin.val i + 1 : Nat) : Real)
  let P : (Fin d → Real) → Nat → Real := fun v r =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i => v i ^ r)
  let t : Nat.Partition n → Nat → Complex := fun nu k =>
    let S := TauCeti.spechtModuleℂ nu
    let cycleClass : Finset (Equiv.Perm (Fin n)) :=
      Finset.filter
        (fun σ : Equiv.Perm (Fin n) =>
          Equiv.Perm.cycleType σ = ({k} : Multiset Nat))
        (Finset.univ : Finset (Equiv.Perm (Fin n)))
    let T : Module.End Complex S :=
      Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
    LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
  ∀ (m : Nat), 2 ≤ m → m ≤ n →
    (∀ (r : Nat), r < m → P a r = P b r) →
    P a m ≠ P b m →
    (∀ (k : Nat), 2 ≤ k → k < m → t lam k = t mu k) ∧
    t lam m - t mu m = Complex.ofReal ((P a m - P b m) / (m : Real)) ∧
    t lam m - t mu m ≠ (0 : Complex)) := by
  classical
  intro n lam mu d hlam hmu
  dsimp only
  intro m hm hmn hprefix hne
  exact assemble_of_laurent_differences n lam mu d hlam hmu m hm hmn hprefix hne
    (hbelow (complexRows lam d) (complexRows mu d) m)
    (hat (complexRows lam d) (complexRows mu d) m)
end KempMomentBridge

/- Final integration of article §4, Proposition 3. The source has no numbered
steps. We retain its binomial cancellation, normalized-ratio first term,
falling-factor coefficient and actual Frobenius normalization. The finite
logarithmic-derivative recurrence replaces formal log/exp; its two explicit
product identities are now discharged by derivative_normalizedRatio.
The generic coefficient results apply over Complex. We cast the endpoint's
Real rows explicitly, instead of introducing an unnecessary intermediate
rational field. This preserves the source's purely formal method.
The original Laurent expression is connected by a proved identity, with
exponent +1 for z=w^-1; no conditional character bridge remains.
Kemp's defective illustrative formula (5.23) is not used (see the project's
paper/source-status-and-corrections.txt); the registered Frobenius formula
supplies the actual Specht class-sum charge with all padding/index bounds.
externalLeanVerifications is empty; the reused helper sources are internal.
-/
namespace KempMomentBridge

lemma frobeniusCoefficient_eq_powerSeries {d : ℕ} (a : Fin d → ℂ) (k : ℕ) :
    frobeniusCoefficient a k =
      PowerSeries.coeff (k+1) (fallingFactorSeries k * normalizedRatio a (k : ℂ)) := by
  exact originalF_coefficient_eq_powerSeries a k

lemma frobeniusCoefficient_lower_difference {d : ℕ} (a b : Fin d → ℂ) (m : ℕ)
    (hm : ∀ r, r < m → moment a r = moment b r)
    (k : ℕ) (hk : 2 ≤ k) (hkm : k < m) :
    frobeniusCoefficient a k - frobeniusCoefficient b k = 0 := by
  rw [frobeniusCoefficient_eq_powerSeries, frobeniusCoefficient_eq_powerSeries,
    ← map_sub, ← mul_sub]
  exact fallingFactor_lower_index a b k m hk hkm hm
    (derivative_normalizedRatio a (k : ℂ)) (derivative_normalizedRatio b (k : ℂ))

lemma frobeniusCoefficient_first_difference {d : ℕ} (a b : Fin d → ℂ) (m : ℕ)
    (hm : ∀ r, r < m → moment a r = moment b r) :
    frobeniusCoefficient a m - frobeniusCoefficient b m =
      -(m : ℂ)*(moment a m-moment b m) := by
  rw [frobeniusCoefficient_eq_powerSeries, frobeniusCoefficient_eq_powerSeries,
    ← map_sub, ← mul_sub]
  exact fallingFactor_first_index a b m hm
    (derivative_normalizedRatio a (m : ℂ)) (derivative_normalizedRatio b (m : ℂ))
end KempMomentBridge


theorem FirstDifferingChargeEqualsFirstDifferingShiftedMoment : (
∀ (n : Nat) (lam mu : Nat.Partition n) (d : Nat),
  YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0 ≤ d →
  YoungDiagram.colLen (YoungDiagram.ofPartition mu) 0 ≤ d →
  let a : Fin d → Real := fun i =>
    (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
      ((Fin.val i + 1 : Nat) : Real)
  let b : Fin d → Real := fun i =>
    (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real) -
      ((Fin.val i + 1 : Nat) : Real)
  let P : (Fin d → Real) → Nat → Real := fun v r =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i => v i ^ r)
  let t : Nat.Partition n → Nat → Complex := fun nu k =>
    let S := TauCeti.spechtModuleℂ nu
    let cycleClass : Finset (Equiv.Perm (Fin n)) :=
      Finset.filter
        (fun σ : Equiv.Perm (Fin n) =>
          Equiv.Perm.cycleType σ = ({k} : Multiset Nat))
        (Finset.univ : Finset (Equiv.Perm (Fin n)))
    let T : Module.End Complex S :=
      Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
    LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
  ∀ (m : Nat), 2 ≤ m → m ≤ n →
    (∀ (r : Nat), r < m → P a r = P b r) →
    P a m ≠ P b m →
    (∀ (k : Nat), 2 ≤ k → k < m → t lam k = t mu k) ∧
    t lam m - t mu m = Complex.ofReal ((P a m - P b m) / (m : Real)) ∧
    t lam m - t mu m ≠ (0 : Complex)
) := by
  exact KempMomentBridge.reviewed_endpoint_of_laurent_differences
    KempMomentBridge.frobeniusCoefficient_lower_difference
    KempMomentBridge.frobeniusCoefficient_first_difference

#print axioms FirstDifferingChargeEqualsFirstDifferingShiftedMoment
#print axioms FrobeniusSingleCycleFormula
