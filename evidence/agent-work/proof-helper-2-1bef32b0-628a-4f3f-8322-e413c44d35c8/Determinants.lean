import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-
Internal helper proofs for the existing FrobeniusSingleCycleFormula endpoint.
The coordinator's finite-alternant route evaluates the identity and moved-row
factorial determinants before using singleCycle_normalization.  This implements
that retained reduction; no character theorem or Laurent identity is assumed.
The article's §4 eq:frob cites Lassalle and has no numbered proof of this
classical input.  The explicit determinant calculation is the approved local
replacement for that unavailable exact Lean supplier, not a translation or
review of the numbered steps of other propositions.

Mathlib revision 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0:
Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde and Matrix.det_vandermonde
(LinearAlgebra/Vandermonde.lean:281,220), applied to descPochhammer, supply
precisely the monic polynomial evaluation determinant.  All factorial zeros,
casts, row replacements, and reversed-column signs below are proved locally.
Works over any characteristic-zero field, hence in particular over ℂ.
-/
open scoped BigOperators
namespace KempFrobenius
variable {K : Type*} [Field K] [CharZero K]

def reciprocalFactorial (m : ℤ) : K :=
  if 0 ≤ m then ((m.toNat.factorial : ℕ) : K)⁻¹ else 0

def factorialMatrix {d : ℕ} (β : Fin d → ℕ) : Matrix (Fin d) (Fin d) K :=
  fun i j => reciprocalFactorial ((β i : ℤ) - (j.val : ℤ))

def movedFactorialMatrix {d : ℕ} (β : Fin d → ℕ) (i : Fin d) (k : ℕ) :
    Matrix (Fin d) (Fin d) K :=
  fun r j => reciprocalFactorial
    ((β r : ℤ) - (if r = i then (k : ℤ) else 0) - (j.val : ℤ))

omit [CharZero K] in
lemma reciprocalFactorial_neg {m : ℤ} (hm : m < 0) :
    reciprocalFactorial (K := K) m = 0 := by
  simp [reciprocalFactorial, not_le.mpr hm]

lemma reciprocalFactorial_sub (b j : ℕ) :
    reciprocalFactorial (K := K) ((b : ℤ) - j) =
      (b.descFactorial j : K) / (b.factorial : K) := by
  by_cases h : j ≤ b
  · have he : ((b : ℤ) - j).toNat = b-j := by omega
    have hf : (b.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
    have hg : ((b-j).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (b-j)
    have hh : ((b-j).factorial : K) * (b.descFactorial j : K) = b.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial h
    simp only [reciprocalFactorial, ite_eq_left (by omega : 0 ≤ (b : ℤ) - j), he]
    apply (eq_div_iff hf).mpr
    rw [← hh]
    field_simp
  · rw [reciprocalFactorial_neg (by omega), Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

lemma det_factorialMatrix {d : ℕ} (β : Fin d → ℕ) :
    (factorialMatrix (K := K) β).det =
      ((∏ i : Fin d, (β i).factorial : ℕ) : K)⁻¹ *
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ((β j : K) - (β i : K)) := by
  have hm : factorialMatrix (K := K) β =
      Matrix.of fun i j => ((β i).factorial : K)⁻¹ *
        (Matrix.of fun i j : Fin d => (descPochhammer K j.val).eval (β i : K)) i j := by
    ext i j
    simp only [factorialMatrix, Matrix.of_apply, reciprocalFactorial_sub,
      descPochhammer_eval_eq_descFactorial]
    ring
  rw [hm, Matrix.det_mul_column]
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i => (β i : K)) (fun j : Fin d => descPochhammer K j.val)
    (fun j => descPochhammer_natDegree K j.val)
    (fun j => monic_descPochhammer K j.val)]
  simp only [Matrix.det_vandermonde, Nat.cast_prod, Finset.prod_inv_distrib]

lemma det_factorialMatrix_ne_zero {d : ℕ} (β : Fin d → ℕ)
    (hβ : Function.Injective β) : (factorialMatrix (K := K) β).det ≠ 0 := by
  rw [det_factorialMatrix]
  apply mul_ne_zero
  · exact inv_ne_zero (by exact_mod_cast
      (show (∏ i : Fin d, (β i).factorial) ≠ 0 from
        Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.factorial_ne_zero (β i))))
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    intro h
    have : β j = β i := by exact_mod_cast h
    exact (Finset.mem_Ioi.mp hj).ne (hβ this).symm

omit [CharZero K] in
lemma movedFactorialMatrix_of_le {d : ℕ} (β : Fin d → ℕ) (i : Fin d)
    (k : ℕ) (hk : k ≤ β i) :
    movedFactorialMatrix (K := K) β i k = factorialMatrix (Function.update β i (β i-k)) := by
  classical
  ext r j
  by_cases hr : r = i
  · subst r
    simp only [movedFactorialMatrix, factorialMatrix, Function.update_self, ite_true]
    congr 1
    omega
  · simp [movedFactorialMatrix, factorialMatrix, hr]

omit [CharZero K] in
lemma movedFactorialMatrix_det_of_lt {d : ℕ} (β : Fin d → ℕ) (i : Fin d)
    (k : ℕ) (hk : β i < k) :
    (movedFactorialMatrix (K := K) β i k).det = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  exact reciprocalFactorial_neg (by simp only [ite_true]; omega)

omit [CharZero K] in
lemma movedFactorialMatrix_det_collision {d : ℕ} (β : Fin d → ℕ) (i j : Fin d)
    (k : ℕ) (hij : i ≠ j) (h : (β i : ℤ) - k = β j) :
    (movedFactorialMatrix (K := K) β i k).det = 0 := by
  apply Matrix.det_zero_of_row_eq hij
  funext c
  simp only [movedFactorialMatrix, ite_true, ite_eq_right hij.symm, sub_zero, h]


omit [CharZero K] in
lemma pairProduct_incident {d : ℕ} (i : Fin d) (r : Fin d → K) :
    (∏ u : Fin d, ∏ v ∈ Finset.Ioi u,
      (if u = i then r v else 1) * (if v = i then r u else 1)) =
    ∏ j ∈ Finset.univ.erase i, r j := by
  classical
  simp_rw [Finset.prod_mul_distrib]
  have hleft : (∏ u : Fin d, ∏ v ∈ Finset.Ioi u, if u = i then r v else 1) =
      ∏ v ∈ Finset.Ioi i, r v := by
    simp only [Finset.prod_ite_irrel, Finset.prod_const_one]
    simp
  have hright : (∏ u : Fin d, ∏ v ∈ Finset.Ioi u, if v = i then r u else 1) =
      ∏ u ∈ Finset.Iio i, r u := by
    simp only [Finset.prod_ite_eq', Finset.mem_Ioi]
    rw [← Finset.prod_filter]
    congr 1
    ext u
    simp
  rw [hleft, hright, ← Finset.prod_union (Finset.disjoint_Ioi_Iio i)]
  congr 1
  ext j
  simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio,
    Finset.mem_erase, Finset.mem_univ, and_true]
  omega

omit [CharZero K] in
lemma vandermonde_update_ratio {d : ℕ} (v : Fin d → K)
    (hv : Function.Injective v) (i : Fin d) (x : K) :
    (Matrix.vandermonde (Function.update v i x)).det /
        (Matrix.vandermonde v).det =
      ∏ j ∈ Finset.univ.erase i, (x-v j)/(v i-v j) := by
  classical
  have hpair (u w : Fin d) (huw : u < w) :
      Function.update v i x w - Function.update v i x u =
      (v w-v u) *
        ((if u = i then (x-v w)/(v i-v w) else 1) *
         (if w = i then (x-v u)/(v i-v u) else 1)) := by
    have hne : v w-v u ≠ 0 := sub_ne_zero.mpr (fun h => huw.ne (hv h).symm)
    by_cases hu : u = i
    · subst u
      have hw : w ≠ i := huw.ne'
      simp only [Function.update_self, Function.update_of_ne hw, ite_true, ite_eq_right hw,
        mul_one]
      have hne' : v i - v w ≠ 0 := sub_ne_zero.mpr (fun h => huw.ne (hv h))
      field_simp [hne']
      ring
    · by_cases hw : w = i
      · subst w
        simp only [Function.update_self, Function.update_of_ne hu, ite_true, ite_eq_right hu,
          one_mul]
        exact (mul_div_cancel₀ _ hne).symm
      · simp [hu, hw]
  have he : (Matrix.vandermonde (Function.update v i x)).det =
      (Matrix.vandermonde v).det *
        ∏ j ∈ Finset.univ.erase i, (x-v j)/(v i-v j) := by
    simp only [Matrix.det_vandermonde]
    calc
      _ = ∏ u : Fin d, ∏ w ∈ Finset.Ioi u,
          (v w-v u) * ((if u = i then (x-v w)/(v i-v w) else 1) *
          (if w = i then (x-v u)/(v i-v u) else 1)) := by
        apply Finset.prod_congr rfl
        intro u hu
        apply Finset.prod_congr rfl
        intro w hw
        exact hpair u w (Finset.mem_Ioi.mp hw)
      _ = _ := by
        have hh := pairProduct_incident i (fun j => (x-v j)/(v i-v j))
        simp only [Finset.prod_mul_distrib] at hh ⊢
        rw [hh]
  rw [he]
  exact mul_div_cancel_left₀ _ (Matrix.det_vandermonde_ne_zero_iff.mpr hv)


lemma det_factorialMatrix_vandermonde {d : ℕ} (β : Fin d → ℕ) :
    (factorialMatrix (K := K) β).det =
      (∏ r : Fin d, ((β r).factorial : K))⁻¹ *
        (Matrix.vandermonde (fun r => (β r : K))).det := by
  rw [det_factorialMatrix, Matrix.det_vandermonde, Nat.cast_prod]

lemma det_factorialMatrix_update_ratio {d : ℕ} (β : Fin d → ℕ)
    (hβ : Function.Injective β) (i : Fin d) (b : ℕ) :
    (factorialMatrix (K := K) (Function.update β i b)).det /
      (factorialMatrix (K := K) β).det =
      ((β i).factorial : K) / (b.factorial : K) *
        ∏ j ∈ Finset.univ.erase i, ((b : K)-(β j : K))/((β i : K)-(β j : K)) := by
  classical
  have hc : Function.Injective (fun r => (β r : K)) := by
    intro r s h
    apply hβ
    change (β r : K) = (β s : K) at h
    exact_mod_cast h
  have hcast : (fun r => (Function.update β i b r : K)) =
      Function.update (fun r => (β r : K)) i (b : K) := by
    funext r
    by_cases h : r = i <;> simp [h]
  have hfac : (fun r => ((Function.update β i b r).factorial : K)) =
      Function.update (fun r => ((β r).factorial : K)) i (b.factorial : K) := by
    funext r
    by_cases h : r = i <;> simp [h]
  have hp : (∏ r : Fin d, ((β r).factorial : K)) =
      ((β i).factorial : K) * ∏ r ∈ Finset.univ.erase i, ((β r).factorial : K) := by
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hp' : (∏ r : Fin d, ((Function.update β i b r).factorial : K)) =
      (b.factorial : K) * ∏ r ∈ Finset.univ.erase i, ((β r).factorial : K) := by
    rw [hfac, Finset.prod_update_of_mem (Finset.mem_univ i),
      Finset.sdiff_singleton_eq_erase]
  rw [det_factorialMatrix_vandermonde, det_factorialMatrix_vandermonde,
    hcast, hp, hp']
  calc
    _ = ((β i).factorial : K) / (b.factorial : K) *
        ((Matrix.vandermonde (Function.update (fun r => (β r : K)) i (b : K))).det /
          (Matrix.vandermonde (fun r => (β r : K))).det) := by
      have hP : (∏ r ∈ Finset.univ.erase i, ((β r).factorial : K)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro r hr
        exact_mod_cast Nat.factorial_ne_zero (β r)
      field_simp

    _ = _ := by rw [vandermonde_update_ratio _ hc]

lemma factorial_div_factorial (b k : ℕ) (hk : k ≤ b) :
    (b.factorial : K) / ((b-k).factorial : K) = (b.descFactorial k : K) := by
  apply (div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero (b-k))).mpr
  have h : ((b-k).factorial : K) * (b.descFactorial k : K) = b.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  exact h.symm.trans (mul_comm _ _)

lemma movedFactorialMatrix_ratio {d : ℕ} (β : Fin d → ℕ)
    (hβ : Function.Injective β) (i : Fin d) (k : ℕ) :
    (movedFactorialMatrix (K := K) β i k).det /
      (factorialMatrix (K := K) β).det =
      ((β i).descFactorial k : K) *
        ∏ j ∈ Finset.univ.erase i,
          ((β i : K)-(β j : K)-(k : K))/((β i : K)-(β j : K)) := by
  by_cases hk : k ≤ β i
  · rw [movedFactorialMatrix_of_le β i k hk,
      det_factorialMatrix_update_ratio β hβ, factorial_div_factorial _ _ hk]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Nat.cast_sub hk]
    congr 1
    ring
  · rw [movedFactorialMatrix_det_of_lt β i k (by omega),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

lemma sum_movedFactorialMatrix_ratio {d : ℕ} (β : Fin d → ℕ)
    (hβ : StrictAnti β) (k : ℕ) :
    (∑ i : Fin d, (movedFactorialMatrix (K := K) β i k).det) /
      (factorialMatrix (K := K) β).det =
      ∑ i : Fin d, ((β i).descFactorial k : K) *
        ∏ j ∈ Finset.univ.erase i,
          ((β i : K)-(β j : K)-(k : K))/((β i : K)-(β j : K)) := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [div_eq_mul_inv] using
    (movedFactorialMatrix_ratio (K := K) β hβ.injective i k)


/-- Column order used by the staircase alternant: d-1, ..., 0. -/
def coefficientFactorialMatrix {d : ℕ} (β : Fin d → ℕ) : Matrix (Fin d) (Fin d) K :=
  (factorialMatrix β).submatrix id Fin.revPerm

def movedCoefficientFactorialMatrix {d : ℕ} (β : Fin d → ℕ) (i : Fin d) (k : ℕ) :
    Matrix (Fin d) (Fin d) K :=
  (movedFactorialMatrix β i k).submatrix id Fin.revPerm

omit [CharZero K] in
lemma reverse_pairProduct {d : ℕ} (v : Fin d → K) :
    (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (v j.rev-v i.rev)) =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (v i-v j) := by
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ => ⟨p.2.rev, p.1.rev⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simpa only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi,
      Fin.rev_lt_rev] using hp
  · intro p hp q hq hpq
    apply Sigma.ext
    · have h := congrArg (fun p : (Σ _ : Fin d, Fin d) => p.2.rev) hpq
      simpa using h
    · have h := congrArg (fun p : (Σ _ : Fin d, Fin d) => p.1.rev) hpq
      simpa using h
  · intro p hp
    refine ⟨⟨p.2.rev, p.1.rev⟩, ?_, ?_⟩
    · simpa only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi,
        Fin.rev_lt_rev] using hp
    · simp
  · intro p hp
    simp

lemma det_coefficientFactorialMatrix {d : ℕ} (β : Fin d → ℕ) :
    (coefficientFactorialMatrix (K := K) β).det =
      (∏ r : Fin d, ((β r).factorial : K))⁻¹ *
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ((β i : K)-(β j : K)) := by
  have h : (factorialMatrix (K := K) (fun r => β r.rev)) =
      (coefficientFactorialMatrix β).submatrix Fin.revPerm Fin.revPerm := by
    ext r j
    simp [coefficientFactorialMatrix, factorialMatrix, Matrix.submatrix_apply]
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm (coefficientFactorialMatrix β),
    ← h, det_factorialMatrix]
  rw [reverse_pairProduct (fun i => (β i : K))]
  congr 2
  simp only [Nat.cast_prod]
  exact Equiv.prod_comp Fin.revPerm (fun r => ((β r).factorial : K))

lemma movedCoefficientFactorialMatrix_ratio {d : ℕ} (β : Fin d → ℕ)
    (hβ : Function.Injective β) (i : Fin d) (k : ℕ) :
    (movedCoefficientFactorialMatrix (K := K) β i k).det /
      (coefficientFactorialMatrix (K := K) β).det =
      ((β i).descFactorial k : K) *
        ∏ j ∈ Finset.univ.erase i,
          ((β i : K)-(β j : K)-(k : K))/((β i : K)-(β j : K)) := by
  classical
  have hsign : ((Fin.revPerm (n := d)).sign : K) ≠ 0 := by simp
  rw [movedCoefficientFactorialMatrix, coefficientFactorialMatrix,
    Matrix.det_permute' Fin.revPerm, Matrix.det_permute' Fin.revPerm,
    mul_div_mul_left _ _ hsign]
  exact movedFactorialMatrix_ratio β hβ i k

lemma sum_movedCoefficientFactorialMatrix_ratio {d : ℕ} (β : Fin d → ℕ)
    (hβ : StrictAnti β) (k : ℕ) :
    (∑ i : Fin d, (movedCoefficientFactorialMatrix (K := K) β i k).det) /
      (coefficientFactorialMatrix (K := K) β).det =
      ∑ i : Fin d, ((β i).descFactorial k : K) *
        ∏ j ∈ Finset.univ.erase i,
          ((β i : K)-(β j : K)-(k : K))/((β i : K)-(β j : K)) := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [div_eq_mul_inv] using
    (movedCoefficientFactorialMatrix_ratio (K := K) β hβ.injective i k)


lemma beta_sub_ne_zero {d : ℕ} (β : Fin d → ℕ) (hβ : StrictAnti β)
    {i j : Fin d} (hij : i ≠ j) : (β i : K)-(β j : K) ≠ 0 := by
  intro h
  apply hij
  apply hβ.injective
  exact_mod_cast (sub_eq_zero.mp h)

lemma det_coefficientFactorialMatrix_ne_zero {d : ℕ} (β : Fin d → ℕ)
    (hβ : StrictAnti β) : (coefficientFactorialMatrix (K := K) β).det ≠ 0 := by
  rw [coefficientFactorialMatrix, Matrix.det_permute' Fin.revPerm]
  exact mul_ne_zero (by simp) (det_factorialMatrix_ne_zero β hβ.injective)

omit [CharZero K] in
lemma movedCoefficientFactorialMatrix_det_of_lt {d : ℕ} (β : Fin d → ℕ) (i : Fin d)
    (k : ℕ) (hk : β i < k) :
    (movedCoefficientFactorialMatrix (K := K) β i k).det = 0 := by
  rw [movedCoefficientFactorialMatrix, Matrix.det_permute' Fin.revPerm,
    movedFactorialMatrix_det_of_lt β i k hk, mul_zero]

omit [CharZero K] in
lemma movedCoefficientFactorialMatrix_det_collision {d : ℕ} (β : Fin d → ℕ)
    (i j : Fin d) (k : ℕ) (hij : i ≠ j) (h : (β i : ℤ)-k = β j) :
    (movedCoefficientFactorialMatrix (K := K) β i k).det = 0 := by
  rw [movedCoefficientFactorialMatrix, Matrix.det_permute' Fin.revPerm,
    movedFactorialMatrix_det_collision β i j k hij h, mul_zero]

omit [CharZero K] in
lemma beadRatio_of_lt {d : ℕ} (β : Fin d → ℕ) (i : Fin d)
    (k : ℕ) (hk : β i < k) :
    ((β i).descFactorial k : K) * ∏ j ∈ Finset.univ.erase i,
      ((β i : K)-(β j : K)-(k : K))/((β i : K)-(β j : K)) = 0 := by
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hk, Nat.cast_zero, zero_mul]

lemma beadRatio_collision {d : ℕ} (β : Fin d → ℕ) (i j : Fin d)
    (k : ℕ) (hij : i ≠ j) (h : (β i : ℤ)-k = β j) :
    ((β i).descFactorial k : K) * ∏ j ∈ Finset.univ.erase i,
      ((β i : K)-(β j : K)-(k : K))/((β i : K)-(β j : K)) = 0 := by
  have h' : (β i : K)-(k : K) = (β j : K) := by exact_mod_cast h
  have hz : (β i : K)-(β j : K)-(k : K) = 0 := by
    calc
      _ = ((β i : K)-(k : K))-(β j : K) := by ring
      _ = 0 := by rw [h', sub_self]
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    (by rw [hz, zero_div]), mul_zero]

end KempFrobenius

#print axioms KempFrobenius.reciprocalFactorial_sub
#print axioms KempFrobenius.det_factorialMatrix
#print axioms KempFrobenius.det_factorialMatrix_ne_zero
#print axioms KempFrobenius.movedFactorialMatrix_det_of_lt
#print axioms KempFrobenius.movedFactorialMatrix_det_collision
#print axioms KempFrobenius.vandermonde_update_ratio
#print axioms KempFrobenius.det_factorialMatrix_update_ratio
#print axioms KempFrobenius.factorial_div_factorial
#print axioms KempFrobenius.movedFactorialMatrix_ratio
#print axioms KempFrobenius.sum_movedFactorialMatrix_ratio
#print axioms KempFrobenius.det_coefficientFactorialMatrix
#print axioms KempFrobenius.movedCoefficientFactorialMatrix_ratio
#print axioms KempFrobenius.sum_movedCoefficientFactorialMatrix_ratio
#print axioms KempFrobenius.beta_sub_ne_zero
#print axioms KempFrobenius.det_coefficientFactorialMatrix_ne_zero
#print axioms KempFrobenius.movedCoefficientFactorialMatrix_det_of_lt
#print axioms KempFrobenius.movedCoefficientFactorialMatrix_det_collision
#print axioms KempFrobenius.beadRatio_of_lt
#print axioms KempFrobenius.beadRatio_collision

#check Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
#print axioms Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
#check Matrix.det_vandermonde
#print axioms Matrix.det_vandermonde
#check descPochhammer_eval_eq_descFactorial
#print axioms descPochhammer_eval_eq_descFactorial
