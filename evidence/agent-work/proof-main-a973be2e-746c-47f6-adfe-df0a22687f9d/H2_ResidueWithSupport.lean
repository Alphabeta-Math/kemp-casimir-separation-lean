import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.Combinatorics.Young.BetaNumbers
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Complex.Basic

open scoped BigOperators

/- The article cites Lassalle for the single-cycle formula.  The coordinator's
finite-alternant route replaces that citation by an explicit derivation. These
local lemmas close the trace/class-size and coefficient-isolation parts of
that route; they do not assume or assert its still missing factorial-determinant
and character-to-Laurent calculations.

The registered FiniteRankSchurBialternant endpoint exposes an integral
fraction-field witness. Here the same compiled supplier is used directly in
its multiplication form over ℂ and its actual equivFin renaming, as needed
by the character expansion. This scalar specialization changes no endpoint.
The source-status report identifies Kemp (5.23), printed p.16/PDF p.17,
as dropping the empty-partition constant. No low-degree expansion from that
equation is used: the class size and trace normalization are proved exactly.

Suppliers: TauCeti b2350004c40546f72a9ed4f47921b94b9517174e; mathlib
048fffa1dbcd080d3058fab41d8c188168595c22, both Apache-2.0. All helper
proofs below are newly authored internal artifacts, not external proofs. -/
namespace KempFrobenius

attribute [local instance] Classical.propDecidable

def singleCyclePartition (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : n.Partition where
  parts := {k} + Multiset.replicate (n-k) 1
  parts_pos := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · have : x = k := by simpa using hx
      omega
    · have : x = 1 := Multiset.eq_of_mem_replicate hx
      omega
  parts_sum := by simp; omega

lemma singleCycle_class_index {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (σ : Equiv.Perm (Fin n)) (hσ : σ.cycleType = {k}) :
    ConjClasses.mk σ = TauCeti.partitionEquivConjClasses n
      (singleCyclePartition n k hk hkn) := by
  apply (TauCeti.partitionEquivConjClasses n).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Nat.Partition.ext
  rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, Equiv.Perm.parts_partition]
  have hs : σ.support.card = k := by
    rw [← Equiv.Perm.sum_cycleType, hσ]
    simp
  simp only [hσ, hs, Fintype.card_fin, singleCyclePartition]

lemma singleCycle_character {n k : ℕ} (lam : n.Partition)
    (hk : 2 ≤ k) (hkn : k ≤ n)
    (σ : Equiv.Perm (Fin n)) (hσ : σ.cycleType = {k}) :
    (TauCeti.spechtModuleℂ lam).character σ =
      (TauCeti.spechtCharValue lam (singleCyclePartition n k hk hkn) : ℂ) := by
  rw [TauCeti.character_spechtModuleℂ_intCast,
    TauCeti.spechtCharValue_eq_spechtChar lam _ (singleCycle_class_index hk hkn σ hσ)]

lemma complex_dimension_ne_zero {n : ℕ} (lam : n.Partition) :
    (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℂ) ≠ 0 := by
  rw [TauCeti.finrank_spechtModuleℂ]
  have hp := TauCeti.spechtChar_one_pos lam
  rw [TauCeti.spechtChar_one] at hp
  exact_mod_cast (show Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) ≠ 0 by omega)

lemma singleCycle_card_mul {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    k * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {k})).card =
      n.descFactorial k := by
  rw [Equiv.Perm.card_of_cycleType_singleton hk (by simpa using hkn),
    Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose]
  rw [← mul_assoc, Nat.mul_factorial_pred (by omega : k ≠ 0)]

lemma singleCycle_trace {n k : ℕ} (lam : n.Partition)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam)
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {k}),
        (TauCeti.spechtModuleℂ lam).ρ σ) =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {k})).card : ℂ) *
      (TauCeti.spechtCharValue lam (singleCyclePartition n k hk hkn) : ℂ) := by
  classical
  rw [map_sum]
  calc
    _ = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {k}),
        (TauCeti.spechtCharValue lam (singleCyclePartition n k hk hkn) : ℂ) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      exact singleCycle_character lam hk hkn σ (Finset.mem_filter.mp hσ).2
    _ = _ := by simp

lemma singleCycle_normalization {n k : ℕ} (lam : n.Partition)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam)
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {k}),
        (TauCeti.spechtModuleℂ lam).ρ σ) /
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℂ) =
      (n.descFactorial k : ℂ) / (k : ℂ) *
        (TauCeti.spechtCharValue lam (singleCyclePartition n k hk hkn) : ℂ) /
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℂ) := by
  rw [singleCycle_trace lam hk hkn]
  have hc := singleCycle_card_mul hk hkn
  have hc' : (k : ℂ) *
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {k})).card : ℂ) =
      (n.descFactorial k : ℂ) := by exact_mod_cast hc
  rw [← hc']
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp

/- Strict beta numbers isolate the chosen Schur term without a new
prerequisite.  This is the first finite-alternant reduction of the
coordinator route, including the vanishing of shapes taller than the alphabet. -/
lemma diagram_eq_of_beta_perm {d : ℕ} (μ ν : YoungDiagram)
    (hμ : μ.colLen 0 ≤ d) (hν : ν.colLen 0 ≤ d) (τ : Equiv.Perm (Fin d))
    (h : (fun i : Fin d => μ.betaNumber d i) ∘ τ =
      (fun i : Fin d => ν.betaNumber d i)) : μ = ν := by
  have hτ : τ = 1 := StrictAnti.perm_eq
    (h ▸ ν.strictAnti_betaNumber d)
    (by simpa only [Function.comp_def, Equiv.Perm.one_apply] using μ.strictAnti_betaNumber d)
  subst τ
  apply YoungDiagram.eq_of_betaNumber_eq hμ hν
  intro i hi
  exact congrFun h ⟨i, hi⟩

lemma coeff_beta_alternant {d : ℕ} (μ ν : YoungDiagram)
    (hμ : μ.colLen 0 ≤ d) (hν : ν.colLen 0 ≤ d) :
    (TauCeti.alternant (Fin d) ℂ (fun i => ν.betaNumber d i)).coeff
      (Finsupp.equivFunOnFinite.symm (fun i : Fin d => μ.betaNumber d i)) =
      if ν = μ then 1 else 0 := by
  classical
  by_cases heq : ν = μ
  · subst ν
    have hc := TauCeti.coeff_alternant_of_injective (R := ℂ)
      (μ.strictAnti_betaNumber d).injective (1 : Equiv.Perm (Fin d))
    simpa using hc
  · rw [ite_eq_right heq, TauCeti.coeff_alternant]
    apply Finset.sum_eq_zero
    intro τ hτ
    have hh : (fun i : Fin d => μ.betaNumber d i) ∘ τ =
        (fun i : Fin d => ν.betaNumber d i) := by
      simpa using (Finset.mem_filter.mp hτ).2
    exact (heq (diagram_eq_of_beta_perm μ ν hμ hν τ hh).symm).elim

lemma coeff_schur_mul_alternant {σ : Type*} [Fintype σ] [DecidableEq σ]
    {n : ℕ} (lam μ : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ Fintype.card σ) :
    (TauCeti.schurPoly σ ℂ μ *
      MvPolynomial.rename (Fintype.equivFin σ).symm
        (TauCeti.alternant (Fin (Fintype.card σ)) ℂ
          (fun j => Fintype.card σ - 1 - j))).coeff
      (Finsupp.mapDomain (Fintype.equivFin σ).symm
        (Finsupp.equivFunOnFinite.symm
          (fun i : Fin (Fintype.card σ) =>
            (YoungDiagram.ofPartition lam).betaNumber (Fintype.card σ) i))) =
      if μ = lam then 1 else 0 := by
  classical
  by_cases hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ Fintype.card σ
  · rw [TauCeti.schurPoly_mul_alternant μ hμ,
      MvPolynomial.coeff_rename_mapDomain _ (Fintype.equivFin σ).symm.injective,
      coeff_beta_alternant _ _ hlam hμ]
    simp only [YoungDiagram.ofPartition_injective.eq_iff]
  · rw [TauCeti.schurPoly_eq_zero_of_card_lt (σ := σ) (R := ℂ) μ (by
      rw [← YoungDiagram.colLen_zero_ofPartition]
      omega), zero_mul]
    have hne : μ ≠ lam := by
      intro h
      subst μ
      exact hμ hlam
    simp [hne]

lemma frobenius_coefficient {σ : Type*} [Fintype σ] [DecidableEq σ]
    {n : ℕ} (lam ρ : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ Fintype.card σ) :
    (MvPolynomial.psumPart σ ℂ ρ *
      MvPolynomial.rename (Fintype.equivFin σ).symm
        (TauCeti.alternant (Fin (Fintype.card σ)) ℂ
          (fun j => Fintype.card σ - 1 - j))).coeff
      (Finsupp.mapDomain (Fintype.equivFin σ).symm
        (Finsupp.equivFunOnFinite.symm
          (fun i : Fin (Fintype.card σ) =>
            (YoungDiagram.ofPartition lam).betaNumber (Fintype.card σ) i))) =
      (TauCeti.spechtCharValue lam ρ : ℂ) := by
  classical
  rw [TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly,
    Finset.sum_mul, MvPolynomial.coeff_sum]
  simp only [smul_mul_assoc, MvPolynomial.coeff_smul,
    coeff_schur_mul_alternant lam _ hlam]
  simp

/- Relate the signed shifted row to the nonnegative beta number before
cancelling factors.  No bound d ≤ n is used: arbitrary padding is retained. -/
lemma betaNumber_cast_shifted (μ : YoungDiagram) (d : ℕ) (i : Fin d) :
    (μ.betaNumber d i : ℂ) =
      (μ.rowLen i : ℂ) - ((i.val + 1 : ℕ) : ℂ) + (d : ℂ) := by
  have hnat : (d - 1 - i.val) + (i.val + 1) = d := by omega
  have hc : ((d - 1 - i.val : ℕ) : ℂ) + ((i.val + 1 : ℕ) : ℂ) = d := by
    exact_mod_cast hnat
  rw [YoungDiagram.betaNumber_def, Nat.cast_add]
  linear_combination hc

lemma shiftedRows_injective (μ : YoungDiagram) (d : ℕ) :
    Function.Injective (fun i : Fin d =>
      (μ.rowLen i : ℂ) - ((i.val + 1 : ℕ) : ℂ)) := by
  intro i j hij
  dsimp only at hij
  apply (μ.strictAnti_betaNumber d).injective
  have hc : (μ.betaNumber d i : ℂ) = (μ.betaNumber d j : ℂ) := by
    rw [betaNumber_cast_shifted, betaNumber_cast_shifted, hij]
  exact_mod_cast hc

lemma shiftedRows_sub_ne_zero (μ : YoungDiagram) (d : ℕ)
    (i j : Fin d) (hij : i ≠ j) :
    ((μ.rowLen i : ℂ) - ((i.val + 1 : ℕ) : ℂ)) -
      ((μ.rowLen j : ℂ) - ((j.val + 1 : ℕ) : ℂ)) ≠ 0 :=
  sub_ne_zero.mpr (fun h => hij (shiftedRows_injective μ d h))

lemma singleCycle_psumPart {σ : Type*} [Fintype σ] {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    MvPolynomial.psumPart σ ℂ (singleCyclePartition n k hk hkn) =
      MvPolynomial.psum σ ℂ k * MvPolynomial.psum σ ℂ 1 ^ (n-k) := by
  simp [MvPolynomial.psumPart, singleCyclePartition]

end KempFrobenius
#print axioms KempFrobenius.singleCycle_class_index
#print axioms KempFrobenius.singleCycle_character
#print axioms KempFrobenius.complex_dimension_ne_zero
#print axioms KempFrobenius.singleCycle_card_mul
#print axioms KempFrobenius.singleCycle_trace
#print axioms KempFrobenius.singleCycle_normalization
#print axioms KempFrobenius.diagram_eq_of_beta_perm
#print axioms KempFrobenius.coeff_beta_alternant
#print axioms KempFrobenius.coeff_schur_mul_alternant
#print axioms KempFrobenius.frobenius_coefficient
#print axioms KempFrobenius.betaNumber_cast_shifted
#print axioms KempFrobenius.shiftedRows_injective
#print axioms KempFrobenius.shiftedRows_sub_ne_zero
#print axioms KempFrobenius.singleCycle_psumPart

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

namespace KempFrobenius
/-- Connect the checked generic residue identity to the actual shifted rows.
The injectivity proof is included above from the supplied Support.lean source. -/
lemma shiftedRows_residue_to_laurent (μ : YoungDiagram) (d k : ℕ) :
    let a : Fin d → ℂ := fun i => (μ.rowLen i : ℂ) - ((i.val + 1 : ℕ) : ℂ)
    ((∏ h ∈ Finset.range k, (infinityZ + HahnSeries.C ((d : ℂ) - (h : ℂ)))) *
      ∏ i : Fin d, (infinityZ - HahnSeries.C (a i + (k : ℂ))) /
        (infinityZ - HahnSeries.C (a i))).coeff 1 =
      -(k : ℂ) * ∑ i : Fin d,
        (∏ h ∈ Finset.range k, (a i + (d : ℂ) - (h : ℂ))) *
        ∏ j ∈ Finset.univ.erase i, (a i - a j - (k : ℂ)) / (a i - a j) := by
  exact residue_to_laurent _ (shiftedRows_injective μ d) k
end KempFrobenius
#print axioms KempFrobenius.shiftedRows_residue_to_laurent
