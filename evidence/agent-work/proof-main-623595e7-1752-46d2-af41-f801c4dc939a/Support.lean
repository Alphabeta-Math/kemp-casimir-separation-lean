import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.Combinatorics.Young.BetaNumbers
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.RingTheory.LaurentSeries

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
