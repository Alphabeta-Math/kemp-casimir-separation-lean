import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Complex.Basic

/- Internal helper declarations for the existing FrobeniusSingleCycleFormula
endpoint, following the coordinator finite-alternant route. The article section 4,
equation (1), cites Lassalle; it has no numbered proof of this residue calculation.
The unnumbered evidence/research/alternant-route-supplement.txt requests this
explicit algebraic replacement of the citation. We use polynomial division and
finite Lagrange interpolation; no analytic residue theorem is assumed.

Mathlib revision 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0:
Mathlib.LinearAlgebra.Lagrange: Lagrange.eq_interpolate_of_eval_eq,
Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C,
Lagrange.nodal_eq_mul_nodal_erase; Mathlib.Algebra.Polynomial.Div:
Polynomial.degree_modByMonic_lt, Polynomial.modByMonic_add_div,
Polynomial.eval₂_modByMonic_eq_self_of_root. The Laurent-series operations
and Hahn order/leading-coefficient lemmas are from the same pinned mathlib.
The evaluation map sends X to single(-1) 1, not the canonical map at zero.
All denominators are proved nonzero. No new prerequisite ID is introduced. -/

open scoped BigOperators
namespace KempFrobenius
noncomputable def infinityZ : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1

lemma infinityZ_sub_coeff (a : ℂ) :
    (infinityZ - HahnSeries.C a).coeff (-1) = 1 := by
  simp [infinityZ, HahnSeries.C_apply, HahnSeries.coeff_sub]

lemma infinityZ_sub_ne_zero (a : ℂ) : infinityZ - HahnSeries.C a ≠ 0 := by
  intro h
  have := infinityZ_sub_coeff a
  rw [h] at this
  simp at this

lemma infinityZ_sub_order (a : ℂ) : (infinityZ - HahnSeries.C a).order = -1 := by
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [infinityZ_sub_coeff]; exact one_ne_zero)
  · apply (HahnSeries.le_order_iff_forall (infinityZ_sub_ne_zero a)).2
    intro j hj
    simp [infinityZ, HahnSeries.C_apply, HahnSeries.coeff_sub,
      ne_of_lt hj, show j ≠ 0 by omega]

lemma infinityZ_sub_inv_coeff (a : ℂ) :
    ((infinityZ - HahnSeries.C a)⁻¹).coeff 1 = 1 := by
  let x := infinityZ - HahnSeries.C a
  have hx : x ≠ 0 := infinityZ_sub_ne_zero a
  have ho : x.order = -1 := infinityZ_sub_order a
  have hi : x⁻¹.order = 1 := by
    have hm := HahnSeries.order_mul hx (inv_ne_zero hx)
    rw [mul_inv_cancel₀ hx] at hm
    simp only [HahnSeries.order_one, ho] at hm
    omega
  have hl : x.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, ho]
    exact infinityZ_sub_coeff a
  have hm := HahnSeries.leadingCoeff_mul x x⁻¹
  rw [mul_inv_cancel₀ hx] at hm
  have h1 : (1 : LaurentSeries ℂ).leadingCoeff = 1 := by simp
  rw [h1, hl, one_mul, HahnSeries.leadingCoeff_eq, hi] at hm
  change x⁻¹.coeff 1 = 1
  exact hm.symm

noncomputable def evalInfinity : Polynomial ℂ →+* LaurentSeries ℂ :=
  Polynomial.eval₂RingHom HahnSeries.C infinityZ

lemma coeff_evalInfinity (P : Polynomial ℂ) : (evalInfinity P).coeff 1 = 0 := by
  classical
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [map_add, HahnSeries.coeff_add, hP, hQ] using (add_zero (0 : ℂ))
  | monomial n c =>
    simp [evalInfinity, Polynomial.eval₂_monomial, infinityZ, HahnSeries.C_apply,
      HahnSeries.single_mul_single,
      show (1 : ℤ) ≠ -(n : ℤ) by omega]


lemma polynomial_nodal_decomposition {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℂ) (ha : Set.InjOn a s) (P : Polynomial ℂ) :
    P = Lagrange.nodal s a * (P /ₘ Lagrange.nodal s a) +
      ∑ i ∈ s, Polynomial.C (Lagrange.nodalWeight s a i * P.eval (a i)) *
        Lagrange.nodal (s.erase i) a := by
  have he : P %ₘ Lagrange.nodal s a = Lagrange.interpolate s a (fun i => P.eval (a i)) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ ha
    · simpa only [Lagrange.degree_nodal] using
        Polynomial.degree_modByMonic_lt P (Lagrange.nodal_monic (s := s) (v := a))
    · intro i hi
      exact Polynomial.eval₂_modByMonic_eq_self_of_root
        (f := RingHom.id ℂ) (by simpa using Lagrange.eval_nodal_at_node (v := a) hi)
  nth_rw 1 [← P.modByMonic_add_div (Lagrange.nodal s a)]
  rw [he, Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C, add_comm]
  apply congrArg (fun u => Lagrange.nodal s a * (P /ₘ Lagrange.nodal s a) + u)
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Lagrange.nodal_erase_eq_nodal_div hi, Polynomial.C_mul]
  ring

@[simp] lemma evalInfinity_C (c : ℂ) : evalInfinity (Polynomial.C c) = HahnSeries.C c := by
  simp [evalInfinity]
@[simp] lemma evalInfinity_X : evalInfinity Polynomial.X = infinityZ := by
  simp [evalInfinity]

lemma evalInfinity_nodal {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    evalInfinity (Lagrange.nodal s a) = ∏ i ∈ s, (infinityZ - HahnSeries.C (a i)) := by
  simp [Lagrange.nodal, map_prod]

lemma evalInfinity_nodal_ne_zero {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    evalInfinity (Lagrange.nodal s a) ≠ 0 := by
  rw [evalInfinity_nodal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => infinityZ_sub_ne_zero (a i))

lemma partial_fractions_infinity {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℂ) (ha : Set.InjOn a s) (P : Polynomial ℂ) :
    evalInfinity P / evalInfinity (Lagrange.nodal s a) =
      evalInfinity (P /ₘ Lagrange.nodal s a) +
      ∑ i ∈ s, HahnSeries.C (Lagrange.nodalWeight s a i * P.eval (a i)) /
        (infinityZ - HahnSeries.C (a i)) := by
  have he := congrArg evalInfinity (polynomial_nodal_decomposition s a ha P)
  simp only [map_add, map_mul, map_sum, evalInfinity_C] at he
  rw [he, add_div, mul_div_cancel_left₀ _ (evalInfinity_nodal_ne_zero s a)]
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  apply congrArg (fun u => evalInfinity (P /ₘ Lagrange.nodal s a) + u)
  apply Finset.sum_congr rfl
  intro i hi
  have hq := congrArg evalInfinity (Lagrange.nodal_eq_mul_nodal_erase (v := a) hi)
  simp only [map_mul, map_sub, evalInfinity_X, evalInfinity_C] at hq
  rw [hq]
  field_simp [infinityZ_sub_ne_zero (a i), evalInfinity_nodal_ne_zero (s.erase i) a]
  rw [map_mul]

lemma coeff_div_nodal_infinity {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℂ) (ha : Set.InjOn a s) (P : Polynomial ℂ) :
    (evalInfinity P / evalInfinity (Lagrange.nodal s a)).coeff 1 =
      ∑ i ∈ s, Lagrange.nodalWeight s a i * P.eval (a i) := by
  rw [partial_fractions_infinity s a ha P, HahnSeries.coeff_add,
    coeff_evalInfinity, zero_add, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [div_eq_mul_inv, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, infinityZ_sub_inv_coeff, mul_one]


lemma shifted_nodal_residue {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℂ) (c : ℂ) (B : Polynomial ℂ) (i : ι) (hi : i ∈ s) :
    Lagrange.nodalWeight s a i *
      (B * Lagrange.nodal s (fun j => a j + c)).eval (a i) =
      -c * (B.eval (a i) * ∏ j ∈ s.erase i, (a i - a j - c) / (a i - a j)) := by
  rw [Polynomial.eval_mul, Lagrange.eval_nodal,
    ← Finset.mul_prod_erase s (fun j => a i - (a j + c)) hi]
  have he : a i - (a i + c) = -c := by ring
  rw [he, Lagrange.nodalWeight]
  have hp : (∏ j ∈ s.erase i, (a i - a j)⁻¹) *
      (∏ j ∈ s.erase i, (a i - (a j + c))) =
      ∏ j ∈ s.erase i, (a i - a j - c) / (a i - a j) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    rw [div_eq_mul_inv]
    ring
  calc
    _ = -c * (B.eval (a i) * ((∏ j ∈ s.erase i, (a i - a j)⁻¹) *
      (∏ j ∈ s.erase i, (a i - (a j + c))))) := by ring
    _ = _ := by rw [hp]

lemma coeff_shifted_product_infinity {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℂ) (ha : Set.InjOn a s) (c : ℂ) (B : Polynomial ℂ) :
    (evalInfinity B * ∏ i ∈ s,
      (infinityZ - HahnSeries.C (a i + c)) / (infinityZ - HahnSeries.C (a i))).coeff 1 =
      -c * ∑ i ∈ s, B.eval (a i) *
        ∏ j ∈ s.erase i, (a i - a j - c) / (a i - a j) := by
  have he : evalInfinity B * (∏ i ∈ s,
      (infinityZ - HahnSeries.C (a i + c)) / (infinityZ - HahnSeries.C (a i))) =
      evalInfinity (B * Lagrange.nodal s (fun i => a i + c)) /
        evalInfinity (Lagrange.nodal s a) := by
    rw [map_mul, evalInfinity_nodal, evalInfinity_nodal, Finset.prod_div_distrib]
    ring
  rw [he, coeff_div_nodal_infinity s a ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact shifted_nodal_residue s a c B i hi

/-- The residue-to-Laurent reduction needed by the finite-alternant route.
No bound or positivity hypothesis on d or k is used; d=0 is included. -/
lemma residue_to_laurent {d : ℕ} (a : Fin d → ℂ) (ha : Function.Injective a) (k : ℕ) :
    ((∏ h ∈ Finset.range k, (infinityZ + HahnSeries.C ((d : ℂ) - (h : ℂ)))) *
      ∏ i : Fin d, (infinityZ - HahnSeries.C (a i + (k : ℂ))) /
        (infinityZ - HahnSeries.C (a i))).coeff 1 =
      -(k : ℂ) * ∑ i : Fin d,
        (∏ h ∈ Finset.range k, (a i + (d : ℂ) - (h : ℂ))) *
        ∏ j ∈ Finset.univ.erase i, (a i - a j - (k : ℂ)) / (a i - a j) := by
  let B : Polynomial ℂ := ∏ h ∈ Finset.range k,
    (Polynomial.X + Polynomial.C ((d : ℂ) - (h : ℂ)))
  have hB : evalInfinity B =
      ∏ h ∈ Finset.range k, (infinityZ + HahnSeries.C ((d : ℂ) - (h : ℂ))) := by
    simp only [B, map_prod, map_add, evalInfinity_X, evalInfinity_C]
  have he (i : Fin d) : B.eval (a i) =
      ∏ h ∈ Finset.range k, (a i + (d : ℂ) - (h : ℂ)) := by
    simp only [B, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    apply Finset.prod_congr rfl
    intro h hh
    ring
  simpa only [Finset.mem_univ, Finset.sum_const_zero, hB, he] using
    coeff_shifted_product_infinity Finset.univ a ha.injOn (k : ℂ) B

end KempFrobenius
#print axioms KempFrobenius.infinityZ_sub_inv_coeff
#print axioms KempFrobenius.coeff_evalInfinity

#print axioms KempFrobenius.residue_to_laurent

#print axioms KempFrobenius.polynomial_nodal_decomposition
#print axioms KempFrobenius.partial_fractions_infinity
#print axioms KempFrobenius.coeff_div_nodal_infinity
#print axioms KempFrobenius.coeff_shifted_product_infinity
