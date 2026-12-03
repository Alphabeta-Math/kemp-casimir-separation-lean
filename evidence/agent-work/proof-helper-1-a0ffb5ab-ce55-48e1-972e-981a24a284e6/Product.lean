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
#print axioms KempMomentBridge.coeff_inv_linearFactor
#print axioms KempMomentBridge.derivative_normalizedRatio
