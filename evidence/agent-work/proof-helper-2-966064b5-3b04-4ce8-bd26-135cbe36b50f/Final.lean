import Proofs.FrobeniusSingleCycleFormula
import Mathlib.Tactic.LinearCombination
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

#print axioms KempMomentBridge.logDerivative_prefix_eq
#print axioms KempMomentBridge.logDerivative_first_difference
#print axioms KempMomentBridge.normalizedRatio_coeff_comparison
#print axioms KempMomentBridge.fallingFactor_coeff_comparison
#print axioms KempMomentBridge.fallingFactor_lower_index
#print axioms KempMomentBridge.fallingFactor_first_index

#check KempMomentBridge.normalizedRatio_coeff_comparison (K := ℚ)
#check KempMomentBridge.normalizedRatio_coeff_comparison (K := ℂ)
#check KempMomentBridge.fallingFactor_lower_index (K := ℚ)
#check KempMomentBridge.fallingFactor_first_index (K := ℂ)
#check FrobeniusSingleCycleFormula
#print axioms FrobeniusSingleCycleFormula
#print axioms add_pow
#print axioms PowerSeries.coeff_derivative
#print axioms PowerSeries.coeff_mul
