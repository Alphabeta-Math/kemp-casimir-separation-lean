import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.Combinatorics.Young.BetaNumbers
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.RingTheory.LaurentSeries

import Mathlib.Algebra.MvPolynomial.Coeff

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


/- This file continues the existing finite-alternant route, without a new
prerequisite or a character-bridge hypothesis. The article's §4 eq:frob
cites a classical theorem; the coordinator's alternant-route-supplement.txt
replaces that unavailable exact Lean supplier by finite coefficient extraction.
There are no numbered English proof steps for this classical input. -/

section Coefficients
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A requested negative coordinate contributes zero. The subtraction below
is used only inside the branch certifying every requested coordinate exists. -/
noncomputable def factorialTerm (m : ℕ) (b s : σ →₀ ℕ) : ℂ :=
  if s ≤ b ∧ (∑ i, (b i - s i)) = m then
    (m.factorial : ℂ) / ∏ i, ((b i - s i).factorial : ℂ)
  else 0

omit [DecidableEq σ] in
lemma multinomial_complex (u : σ →₀ ℕ) :
    (u.multinomial : ℂ) =
      ((∑ i, u i).factorial : ℂ) / ∏ i, ((u i).factorial : ℂ) := by
  rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  have h := Nat.multinomial_spec (Finset.univ : Finset σ) (fun i => u i)
  have hc : (∏ i, ((u i).factorial : ℂ)) *
      (Nat.multinomial Finset.univ (fun i => u i) : ℂ) =
      ((∑ i, u i).factorial : ℂ) := by exact_mod_cast h
  have hn : (∏ i, ((u i).factorial : ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast Nat.factorial_ne_zero (u i)
  exact (eq_div_iff hn).mpr (by simpa [mul_comm] using hc)

omit [DecidableEq σ] in
lemma coeff_psum_one_pow_mul_monomial (m : ℕ) (b s : σ →₀ ℕ) :
    (MvPolynomial.psum σ ℂ 1 ^ m * MvPolynomial.monomial s 1).coeff b =
      factorialTerm m b s := by
  classical
  rw [MvPolynomial.coeff_mul_monomial', MvPolynomial.psum_one]
  by_cases hs : s ≤ b
  · rw [ite_eq_left hs, mul_one, MvPolynomial.coeff_sum_X_pow_of_fintype]
    have hsum : (b-s).sum (fun _ a => a) = ∑ i, (b i - s i) := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp
    rw [hsum]
    by_cases hm : ∑ i, (b i - s i) = m
    · rw [ite_eq_left hm, multinomial_complex]
      simp only [factorialTerm, hs, hm, and_self, ↓reduceIte, Finsupp.tsub_apply]
    · simp [factorialTerm, hs, hm]
  · simp [factorialTerm, hs]

/-- The monomial associated to one summand in the Leibniz expansion. -/
lemma permuted_X_prod (α : σ → ℕ) (τ : Equiv.Perm σ) :
    (∏ i, (MvPolynomial.X (τ i) : MvPolynomial σ ℂ) ^ α i) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (α ∘ τ.symm)) 1 := by
  have hp : (∏ i, (MvPolynomial.X (τ i) : MvPolynomial σ ℂ) ^ α i) =
      ∏ j, (MvPolynomial.X j : MvPolynomial σ ℂ) ^ α (τ.symm j) := by
    rw [← Equiv.prod_comp τ (fun j =>
      (MvPolynomial.X j : MvPolynomial σ ℂ) ^ α (τ.symm j))]
    simp
  have he : Finsupp.indicator (Finset.univ : Finset σ) (fun i _ => α (τ.symm i)) =
      Finsupp.equivFunOnFinite.symm (α ∘ τ.symm) := by
    ext i
    simp
  rw [hp, MvPolynomial.prod_X_pow, he]

lemma coeff_psum_one_pow_alternant (m : ℕ) (b : σ →₀ ℕ) (α : σ → ℕ) :
    (MvPolynomial.psum σ ℂ 1 ^ m * TauCeti.alternant σ ℂ α).coeff b =
      ∑ τ : Equiv.Perm σ, ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        factorialTerm m b (Finsupp.equivFunOnFinite.symm (α ∘ τ.symm)) := by
  rw [TauCeti.alternant_eq_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [permuted_X_prod, Units.smul_def, zsmul_eq_mul,
    ← map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial σ ℂ)]
  rw [mul_left_comm, MvPolynomial.coeff_C_mul,
    coeff_psum_one_pow_mul_monomial]

lemma coeff_singleCycle_alternant (k m : ℕ) (b : σ →₀ ℕ) (α : σ → ℕ) :
    (MvPolynomial.psum σ ℂ k * MvPolynomial.psum σ ℂ 1 ^ m *
      TauCeti.alternant σ ℂ α).coeff b =
      ∑ τ : Equiv.Perm σ, ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∑ i : σ, factorialTerm m b
          (Finsupp.equivFunOnFinite.symm (α ∘ τ.symm) + Finsupp.single i k) := by
  rw [TauCeti.alternant_eq_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [permuted_X_prod, Units.smul_def, zsmul_eq_mul,
    ← map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial σ ℂ),
    mul_left_comm, MvPolynomial.coeff_C_mul]
  congr 1
  rw [MvPolynomial.psum, Finset.sum_mul, Finset.sum_mul, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.X_pow_eq_monomial]
  rw [mul_comm (MvPolynomial.monomial _ _), mul_assoc,
    MvPolynomial.monomial_mul_monomial, one_mul,
    coeff_psum_one_pow_mul_monomial]
  congr 1
  exact add_comm _ _

end Coefficients

/-- Cancel the *actual* equivalence used by `frobenius_coefficient`, by
transporting the entire polynomial and the requested monomial together. -/
lemma coeff_rename_singleCycle {σ τ : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) (k m : ℕ) (b : σ →₀ ℕ) (α : σ → ℕ) :
    (MvPolynomial.psum τ ℂ k * MvPolynomial.psum τ ℂ 1 ^ m *
      MvPolynomial.rename e (TauCeti.alternant σ ℂ α)).coeff
        (Finsupp.mapDomain e b) =
    (MvPolynomial.psum σ ℂ k * MvPolynomial.psum σ ℂ 1 ^ m *
      TauCeti.alternant σ ℂ α).coeff b := by
  have hp : MvPolynomial.psum τ ℂ k * MvPolynomial.psum τ ℂ 1 ^ m *
      MvPolynomial.rename e (TauCeti.alternant σ ℂ α) =
      MvPolynomial.rename e (MvPolynomial.psum σ ℂ k *
        MvPolynomial.psum σ ℂ 1 ^ m * TauCeti.alternant σ ℂ α) := by
    simp only [map_mul, map_pow, MvPolynomial.rename_psum]
  rw [hp, MvPolynomial.coeff_rename_mapDomain _ e.injective]

lemma coeff_rename_identity {σ τ : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) (m : ℕ) (b : σ →₀ ℕ) (α : σ → ℕ) :
    (MvPolynomial.psum τ ℂ 1 ^ m *
      MvPolynomial.rename e (TauCeti.alternant σ ℂ α)).coeff
        (Finsupp.mapDomain e b) =
    (MvPolynomial.psum σ ℂ 1 ^ m * TauCeti.alternant σ ℂ α).coeff b := by
  have hp : MvPolynomial.psum τ ℂ 1 ^ m *
      MvPolynomial.rename e (TauCeti.alternant σ ℂ α) =
      MvPolynomial.rename e (MvPolynomial.psum σ ℂ 1 ^ m *
        TauCeti.alternant σ ℂ α) := by
    simp only [map_mul, map_pow, MvPolynomial.rename_psum]
  rw [hp, MvPolynomial.coeff_rename_mapDomain _ e.injective]

/-- The actual single-cycle Specht character is the guarded signed finite
factorial sum. The guard forbids truncation of a negative required exponent. -/
lemma singleCycle_character_factorial_sum {n k d : ℕ} (lam : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    (TauCeti.spechtCharValue lam (singleCyclePartition n k hk hkn) : ℂ) =
      ∑ τ : Equiv.Perm (Fin d), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∑ i : Fin d, factorialTerm (n-k)
          (Finsupp.equivFunOnFinite.symm (fun j : Fin d =>
            (YoungDiagram.ofPartition lam).betaNumber d j))
          (Finsupp.equivFunOnFinite.symm (fun j : Fin d =>
            d - 1 - (τ.symm j).val) + Finsupp.single i k) := by
  have h := frobenius_coefficient (σ := Fin d) lam
    (singleCyclePartition n k hk hkn) (by simpa using hlam)
  rw [singleCycle_psumPart hk hkn, coeff_rename_singleCycle] at h
  have h' := Eq.mp (congrArg (fun r : ℕ =>
    (MvPolynomial.psum (Fin r) ℂ k * MvPolynomial.psum (Fin r) ℂ 1 ^ (n-k) *
      TauCeti.alternant (Fin r) ℂ (fun j => r-1-j.val)).coeff
        (Finsupp.equivFunOnFinite.symm (fun j : Fin r =>
          (YoungDiagram.ofPartition lam).betaNumber r j)) =
      (TauCeti.spechtCharValue lam (singleCyclePartition n k hk hkn) : ℂ))
    (Fintype.card_fin d)) h
  rw [coeff_singleCycle_alternant] at h'
  exact h'.symm

/-- The identity class partition, including n=0. -/
def identityPartition (n : ℕ) : n.Partition where
  parts := Multiset.replicate n 1
  parts_pos := by intro x hx; have := Multiset.eq_of_mem_replicate hx; omega
  parts_sum := by simp

lemma identity_class_index (n : ℕ) :
    ConjClasses.mk (1 : Equiv.Perm (Fin n)) =
      TauCeti.partitionEquivConjClasses n (identityPartition n) := by
  apply (TauCeti.partitionEquivConjClasses n).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Nat.Partition.ext
  rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, Equiv.Perm.parts_partition]
  simp [identityPartition]

lemma identity_psumPart {σ : Type*} [Fintype σ] (n : ℕ) :
    MvPolynomial.psumPart σ ℂ (identityPartition n) =
      MvPolynomial.psum σ ℂ 1 ^ n := by
  simp [MvPolynomial.psumPart, identityPartition]

lemma identity_character_factorial_sum {n d : ℕ} (lam : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d) :
    (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℂ) =
      ∑ τ : Equiv.Perm (Fin d), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        factorialTerm n
          (Finsupp.equivFunOnFinite.symm (fun j : Fin d =>
            (YoungDiagram.ofPartition lam).betaNumber d j))
          (Finsupp.equivFunOnFinite.symm (fun j : Fin d =>
            d - 1 - (τ.symm j).val)) := by
  have h := frobenius_coefficient (σ := Fin d) lam (identityPartition n)
    (by simpa using hlam)
  rw [identity_psumPart, coeff_rename_identity] at h
  have h' := Eq.mp (congrArg (fun r : ℕ =>
    (MvPolynomial.psum (Fin r) ℂ 1 ^ n *
      TauCeti.alternant (Fin r) ℂ (fun j => r-1-j.val)).coeff
        (Finsupp.equivFunOnFinite.symm (fun j : Fin r =>
          (YoungDiagram.ofPartition lam).betaNumber r j)) =
      (TauCeti.spechtCharValue lam (identityPartition n) : ℂ))
    (Fintype.card_fin d)) h
  rw [coeff_psum_one_pow_alternant,
    TauCeti.spechtCharValue_eq_spechtChar lam _ (identity_class_index n),
    TauCeti.spechtChar_one] at h'
  simpa only [Function.comp_def, TauCeti.finrank_spechtModuleℂ,
    Int.cast_natCast] using h'.symm


section FactorialProducts
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- An entry for a negative requested factorial is zero, not `1/0!`. -/
noncomputable def invFactorialEntry (b s : ℕ) : ℂ :=
  if s ≤ b then 1 / ((b-s).factorial : ℂ) else 0

omit [DecidableEq σ] in
lemma factorialTerm_product (m : ℕ) (b s : σ →₀ ℕ)
    (hdegree : (∑ i, b i) = m + ∑ i, s i) :
    factorialTerm m b s = (m.factorial : ℂ) *
      ∏ i, invFactorialEntry (b i) (s i) := by
  classical
  by_cases hs : s ≤ b
  · have ha : (∑ i, (b i-s i)) + (∑ i, s i) = ∑ i, b i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hs i))
    have hm : (∑ i, (b i-s i)) = m := by omega
    have hp : (∏ i, invFactorialEntry (b i) (s i)) =
        ∏ i, (1 : ℂ) / ((b i-s i).factorial : ℂ) := by
      apply Finset.prod_congr rfl
      intro i _
      exact ite_eq_left (hs i)
    rw [hp, Finset.prod_div_distrib]
    simp [factorialTerm, hs, hm, div_eq_mul_inv]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ s i ≤ b i := not_forall.mp hs
    have hp : (∏ j, invFactorialEntry (b j) (s j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [invFactorialEntry, hi])
    simp [factorialTerm, hs, hp]

end FactorialProducts

lemma beta_stair_degree {n d : ℕ} (lam : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (τ : Equiv.Perm (Fin d)) :
    (∑ j : Fin d, (YoungDiagram.ofPartition lam).betaNumber d j) =
      n + ∑ j : Fin d, (d-1-(τ.symm j).val) := by
  rw [Equiv.sum_comp τ.symm (fun j : Fin d => d-1-j.val)]
  simpa only [YoungDiagram.card_ofPartition] using
    (YoungDiagram.ofPartition lam).sum_betaNumber hlam

lemma beta_singleCycle_degree {n k d : ℕ} (lam : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (hkn : k ≤ n) (τ : Equiv.Perm (Fin d)) (i : Fin d) :
    (∑ j : Fin d, (YoungDiagram.ofPartition lam).betaNumber d j) =
      (n-k) + ∑ j : Fin d, (d-1-(τ.symm j).val + Finsupp.single i k j) := by
  rw [Finset.sum_add_distrib]
  have hs : (∑ j : Fin d, Finsupp.single i k j) = k := by
    simp [Finsupp.single_apply]
  rw [hs, beta_stair_degree lam hlam τ]
  omega

lemma singleCycle_character_signed_factorials {n k d : ℕ} (lam : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    (TauCeti.spechtCharValue lam (singleCyclePartition n k hk hkn) : ℂ) =
      ∑ τ : Equiv.Perm (Fin d), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∑ i : Fin d, ((n-k).factorial : ℂ) * ∏ j : Fin d,
          invFactorialEntry ((YoungDiagram.ofPartition lam).betaNumber d j)
            (d-1-(τ.symm j).val + Finsupp.single i k j) := by
  rw [singleCycle_character_factorial_sum lam hlam hk hkn]
  apply Finset.sum_congr rfl
  intro τ _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [factorialTerm_product]
  · simp
  · simpa using beta_singleCycle_degree lam hlam hkn τ i

lemma identity_character_signed_factorials {n d : ℕ} (lam : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d) :
    (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℂ) =
      ∑ τ : Equiv.Perm (Fin d), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        (n.factorial : ℂ) * ∏ j : Fin d,
          invFactorialEntry ((YoungDiagram.ofPartition lam).betaNumber d j)
            (d-1-(τ.symm j).val) := by
  rw [identity_character_factorial_sum lam hlam]
  apply Finset.sum_congr rfl
  intro τ _
  rw [factorialTerm_product]
  · simp [mul_assoc]
  · simpa using beta_stair_degree lam hlam τ

/-- The Leibniz formula with each product indexed by matrix rows. -/
lemma det_eq_signed_row_products {σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : Matrix σ σ ℂ) :
    M.det = ∑ τ : Equiv.Perm σ, ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      ∏ j, M j (τ.symm j) := by
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  rw [← Equiv.prod_comp τ (fun j => M j (τ.symm j))]
  simp

/-- The exact finite factorial-determinant formula for the actual single-cycle
character. The matrices contain zeros for negative required exponents. -/
lemma singleCycle_character_factorial_determinants {n k d : ℕ} (lam : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    (TauCeti.spechtCharValue lam (singleCyclePartition n k hk hkn) : ℂ) =
      ((n-k).factorial : ℂ) * ∑ i : Fin d,
        Matrix.det (Matrix.of (fun j l : Fin d =>
          invFactorialEntry ((YoungDiagram.ofPartition lam).betaNumber d j)
            (d-1-l.val + Finsupp.single i k j))) := by
  rw [singleCycle_character_signed_factorials lam hlam hk hkn]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [det_eq_signed_row_products, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [Matrix.of_apply, mul_left_comm]

/-- The identity-class specialization supplies the actual complex Specht
module dimension, for every valid padding length, including the empty shape. -/
lemma identity_character_factorial_determinant {n d : ℕ} (lam : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d) :
    (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℂ) =
      (n.factorial : ℂ) * Matrix.det (Matrix.of (fun j l : Fin d =>
        invFactorialEntry ((YoungDiagram.ofPartition lam).betaNumber d j)
          (d-1-l.val))) := by
  rw [identity_character_signed_factorials lam hlam,
    det_eq_signed_row_products, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [Matrix.of_apply, mul_assoc, mul_left_comm]

end KempFrobenius
#print axioms KempFrobenius.coeff_psum_one_pow_mul_monomial
#print axioms KempFrobenius.coeff_singleCycle_alternant
#print axioms KempFrobenius.coeff_rename_singleCycle
#print axioms KempFrobenius.coeff_rename_identity
#print axioms KempFrobenius.singleCycle_character_factorial_sum
#print axioms KempFrobenius.identity_class_index
#print axioms KempFrobenius.identity_character_factorial_sum
#print axioms KempFrobenius.factorialTerm_product
#print axioms KempFrobenius.beta_stair_degree
#print axioms KempFrobenius.beta_singleCycle_degree
#print axioms KempFrobenius.singleCycle_character_signed_factorials
#print axioms KempFrobenius.identity_character_signed_factorials
#print axioms KempFrobenius.det_eq_signed_row_products
#print axioms KempFrobenius.singleCycle_character_factorial_determinants
#print axioms KempFrobenius.identity_character_factorial_determinant

-- Exact existing library suppliers used in the new finite coefficient calculation.
#check MvPolynomial.coeff_sum_X_pow_of_fintype
#check MvPolynomial.coeff_mul_monomial'
#check Nat.multinomial_spec
#check Finsupp.multinomial_eq_of_support_subset
#check TauCeti.alternant_eq_sum
#check YoungDiagram.sum_betaNumber
#check MvPolynomial.rename_psum
#check MvPolynomial.coeff_rename_mapDomain
#print axioms MvPolynomial.coeff_sum_X_pow_of_fintype
#print axioms Nat.multinomial_spec
#print axioms TauCeti.alternant_eq_sum
#print axioms YoungDiagram.sum_betaNumber
