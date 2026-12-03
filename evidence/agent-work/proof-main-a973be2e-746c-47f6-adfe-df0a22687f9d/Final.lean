import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.Combinatorics.Young.BetaNumbers
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Basic.Complex.Basic
/- Final integration receipt for FrobeniusSingleCycleFormula.
The reviewed English endpoint and its Lean type are unchanged. The coordinator
route is the finite Frobenius expansion, Schur bialternant, guarded factorial
determinants, normalized bead ratios, and algebraic Laurent residues. The
article §4 equation (1) cites Lassalle and gives no numbered proof steps for
this classical input. Replacing that citation by this finite derivation is the
necessary departure already specified by the coordinator; no other route or
new prerequisite is introduced.

The previous internal helper sources are integrated below, with their ordinary
Lean proofs rather than imported temporary oleans:
  FiniteCoefficient.lean (proof-helper-1-cd988aae-7041-4ae1-9402-0e184c1687f5),
  Integration.lean (proof-helper-2-1bef32b0-628a-4f3f-8322-e413c44d35c8),
  PaddingWithSupport.lean (proof-helper-4-5abb3484-824c-4364-aac9-f29bc63bb2ff),
under input.directory/evidence/agent-work/. The last includes the source of
Residue.lean (proof-helper-3-914cbc3b-f4ef-4973-9e64-689f39cb5eb0).
The final connection proves equality of the two guarded factorial entry
conventions, derives the actual-character/dimension ratio, establishes the
positive dimension before cancellation, and obtains k*t_k = sum D_i. The
coefficient calculation on the original F is -k*sum D_i, giving -1/k^2.

externalLeanVerifications is empty; no previous complete endpoint or conditional
bridge is assumed. Supplier hypotheses are discharged in the local declarations,
including the cycle-class index, row bound, injective beta numbers, interpolation
nodes and all Laurent denominators. All imports use existing compiled modules,
with no upstream rebuild. The controller's project package symlinks resolve to
the same compiled TauCeti/mathlib closure; no worker-only import is needed.
The complete exact reconstruction is checked in Final.lean and its axiom output
is in Final.log; BuildReceipt.json records the command, pins and file hashes.
-/

open scoped BigOperators

/- The article cites Lassalle for the single-cycle formula.  The coordinator's
finite-alternant route replaces that citation by an explicit derivation. These
local lemmas close the trace/class-size and coefficient-isolation parts of
that route. The integrated declarations below also prove the factorial-determinant,
character normalization and Laurent calculations, completing this endpoint.

The registered FiniteRankSchurBialternant endpoint exposes an integral
fraction-field witness. Here the same compiled supplier is used directly in
its multiplication form over ℂ and its actual equivFin renaming, as needed
by the character expansion. This scalar specialization changes no endpoint.
The source-status report identifies Kemp (5.23), printed p.16/PDF p.17,
as dropping the empty-partition constant. No low-degree expansion from that
equation is used: the class size and trace normalization are proved exactly.

Suppliers: TauCeti b2350004c40546f72a9ed4f47921b94b9517174e; mathlib
048fffa1dbcd080d3058fab41d8c188168595c22, both Apache-2.0. The support includes the prior internal helper handoffs as source; these are
internal artifacts, not external proofs. No helper .olean is imported. -/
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

namespace KempFrobenius

lemma coefficientFactorialMatrix_apply {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (β : Fin d → ℕ) (r j : Fin d) :
    coefficientFactorialMatrix (K := K) β r j =
      reciprocalFactorial ((β r : ℤ)-((d-1-j.val : ℕ) : ℤ)) := by
  simp [coefficientFactorialMatrix, factorialMatrix, Matrix.submatrix_apply, Fin.rev]
  congr 1
  omega

lemma movedCoefficientFactorialMatrix_apply {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (β : Fin d → ℕ) (i : Fin d) (k : ℕ) (r j : Fin d) :
    movedCoefficientFactorialMatrix (K := K) β i k r j =
      reciprocalFactorial ((β r : ℤ)-(if r=i then (k : ℤ) else 0)-
        ((d-1-j.val : ℕ) : ℤ)) := by
  simp [movedCoefficientFactorialMatrix, movedFactorialMatrix, Matrix.submatrix_apply, Fin.rev]
  congr 1
  omega

/-- Direct specialization to the article's shifted rows, using the supplied
betaNumber_cast_shifted helper source included above, with arbitrary padding. -/
lemma shiftedRow_sum_movedCoefficientFactorialMatrix_ratio (μ : YoungDiagram) (d k : ℕ) :
    let β : Fin d → ℕ := fun i => μ.betaNumber d i
    let a : Fin d → ℂ := fun i => (μ.rowLen i : ℂ)-((i.val+1 : ℕ) : ℂ)
    (∑ i : Fin d, (movedCoefficientFactorialMatrix (K := ℂ) β i k).det) /
      (coefficientFactorialMatrix (K := ℂ) β).det =
      ∑ i : Fin d, (descPochhammer ℂ k).eval (a i+(d : ℂ)) *
        ∏ j ∈ Finset.univ.erase i, (a i-a j-(k : ℂ))/(a i-a j) := by
  dsimp only
  rw [sum_movedCoefficientFactorialMatrix_ratio _ (μ.strictAnti_betaNumber d) k]
  apply Finset.sum_congr rfl
  intro i hi
  have hd (j : Fin d) :
      (μ.betaNumber d i : ℂ)-(μ.betaNumber d j : ℂ) =
        ((μ.rowLen i : ℂ)-((i.val+1 : ℕ) : ℂ))-
        ((μ.rowLen j : ℂ)-((j.val+1 : ℕ) : ℂ)) := by
    rw [betaNumber_cast_shifted, betaNumber_cast_shifted]
    ring
  simp_rw [hd]
  rw [← descPochhammer_eval_eq_descFactorial ℂ (μ.betaNumber d i) k,
    betaNumber_cast_shifted]

end KempFrobenius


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




open scoped BigOperators
namespace KempFrobenius

/- Local padding cancellation for the existing FrobeniusSingleCycleFormula
endpoint. No new prerequisite or character assumption. This implements the
coordinator's finite-alternant route's padding cancellation, with arbitrary d,k.
All differences are in a commutative ring, never truncated natural subtraction.
Mathlib 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. -/

lemma paddingZ_sub_ne_zero (c : ℂ) :
    (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries ℂ) - HahnSeries.C c ≠ 0 := by
  intro h
  have hc := congrArg (fun f : LaurentSeries ℂ => f.coeff (-1)) h
  simp [HahnSeries.coeff_sub, HahnSeries.C_apply] at hc

lemma paddingZ_add_ne_zero (c : ℂ) :
    (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries ℂ) + HahnSeries.C c ≠ 0 := by
  have h := paddingZ_sub_ne_zero (-c)
  simpa only [map_neg, sub_neg_eq_add] using h

lemma falling_shift_mul {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (∏ h ∈ Finset.range k, (x - (h : R))) * (x + 1) =
      (∏ h ∈ Finset.range k, (x + 1 - (h : R))) * (x + 1 - (k : R)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    calc
      _ = ((∏ h ∈ Finset.range k, (x - (h : R))) * (x + 1)) * (x - k) := by ring
      _ = _ := by rw [ih]; ring

lemma padding_range_cross {R : Type*} [CommRing R] (x : R) (d k : ℕ) :
    (∏ h ∈ Finset.range k, (x - (h : R))) *
        (∏ i ∈ Finset.range d, (x + (i : R) + 1)) =
      (∏ h ∈ Finset.range k, (x + (d : R) - (h : R))) *
        (∏ i ∈ Finset.range d, (x - (k : R) + (i : R) + 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    have hs := falling_shift_mul (x + (d : R)) k
    calc
      _ = ((∏ h ∈ Finset.range k, (x - (h : R))) *
          (∏ i ∈ Finset.range d, (x + (i : R) + 1))) * (x + d + 1) := by ring
      _ = ((∏ h ∈ Finset.range k, (x + (d : R) - (h : R))) *
          (x + d + 1)) *
          (∏ i ∈ Finset.range d, (x - (k : R) + (i : R) + 1)) := by rw [ih]; ring
      _ = ((∏ h ∈ Finset.range k, (x + d + 1 - (h : R))) * (x + d + 1 - k)) *
          (∏ i ∈ Finset.range d, (x - (k : R) + (i : R) + 1)) := by rw [hs]
      _ = _ := by simp only [add_assoc]; ring

lemma padding_quotient_cancel {K : Type*} [Field K] (P Q A B C D : K)
    (hB : B ≠ 0) (hC : C ≠ 0) (_hD : D ≠ 0) (h : P * D = Q * B) :
    P * (A / B) / (C / D) = Q * (A / C) := by
  field_simp [hB, hC]
  linear_combination A * h

/-- Exact rewrite of the original F expression to the residue helper's input.
The proof uses no distinctness assumption on a and no size relation on d,k. -/
lemma padding_laurent_cancel {d : ℕ} (a : Fin d → ℂ) (k : ℕ) :
    let z : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1
    let F : LaurentSeries ℂ → LaurentSeries ℂ := fun x =>
      ∏ i : Fin d, (x - HahnSeries.C (a i)) /
        (x + HahnSeries.C ((i.val + 1 : ℕ) : ℂ))
    (∏ h ∈ Finset.range k, (z - HahnSeries.C (h : ℂ))) *
        F (z - HahnSeries.C (k : ℂ)) / F z =
      (∏ h ∈ Finset.range k, (z + HahnSeries.C ((d : ℂ) - (h : ℂ)))) *
        ∏ i : Fin d, (z - HahnSeries.C (a i + (k : ℂ))) /
          (z - HahnSeries.C (a i)) := by
  let z : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1
  let P := ∏ h ∈ Finset.range k, (z - HahnSeries.C (h : ℂ))
  let Q := ∏ h ∈ Finset.range k, (z + HahnSeries.C ((d : ℂ) - (h : ℂ)))
  let A := ∏ i : Fin d, (z - HahnSeries.C (a i + (k : ℂ)))
  let B := ∏ i : Fin d, (z - HahnSeries.C (k : ℂ) +
    HahnSeries.C ((i.val + 1 : ℕ) : ℂ))
  let C := ∏ i : Fin d, (z - HahnSeries.C (a i))
  let D := ∏ i : Fin d, (z + HahnSeries.C ((i.val + 1 : ℕ) : ℂ))
  have hB : B ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have h := paddingZ_add_ne_zero (((i.val + 1 : ℕ) : ℂ) - (k : ℂ))
    convert h using 1 ; simp only [map_sub] ; ring
  have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => paddingZ_sub_ne_zero (a i))
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ =>
    paddingZ_add_ne_zero ((i.val + 1 : ℕ) : ℂ))
  have hc : P * D = Q * B := by
    dsimp only [P, D, Q, B]
    simp only [map_natCast, map_sub, Nat.cast_add, Nat.cast_one, map_add, map_one]
    simp only [← add_assoc]
    rw [← Finset.prod_range (fun i : ℕ => z + (i : LaurentSeries ℂ) + 1),
      ← Finset.prod_range (fun i : ℕ => z - (k : LaurentSeries ℂ) + (i : LaurentSeries ℂ) + 1)]
    convert padding_range_cross z d k using 1 ; congr 1 ;
      apply Finset.prod_congr rfl ; intros ; ring
  have hshift : (∏ i : Fin d,
      (z - HahnSeries.C (k : ℂ) - HahnSeries.C (a i)) /
        (z - HahnSeries.C (k : ℂ) + HahnSeries.C ((i.val + 1 : ℕ) : ℂ))) = A / B := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [map_add]
    congr 1
    ring
  change P * (∏ i : Fin d,
      (z - HahnSeries.C (k : ℂ) - HahnSeries.C (a i)) /
        (z - HahnSeries.C (k : ℂ) + HahnSeries.C ((i.val + 1 : ℕ) : ℂ))) /
      (∏ i : Fin d, (z - HahnSeries.C (a i)) /
        (z + HahnSeries.C ((i.val + 1 : ℕ) : ℂ))) =
      Q * ∏ i : Fin d, (z - HahnSeries.C (a i + (k : ℂ))) /
        (z - HahnSeries.C (a i))
  rw [hshift, Finset.prod_div_distrib, Finset.prod_div_distrib]
  exact padding_quotient_cancel P Q A B C D hB hC hD hc

end KempFrobenius


namespace KempFrobenius

/-- Connect the original endpoint's Laurent expression to the finite beta-number
residue sum. This is only its padding/residue reduction; it does not assert the
remaining character/factorial-determinant formula. -/
lemma shiftedRows_originalF_coefficient (μ : YoungDiagram) (d k : ℕ) :
    let a : Fin d → ℂ := fun i => (μ.rowLen i : ℂ) - ((i.val + 1 : ℕ) : ℂ)
    let z : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1
    let F : LaurentSeries ℂ → LaurentSeries ℂ := fun x =>
      ∏ i : Fin d, (x - HahnSeries.C (a i)) /
        (x + HahnSeries.C ((i.val + 1 : ℕ) : ℂ))
    ((∏ h ∈ Finset.range k, (z - HahnSeries.C (h : ℂ))) *
        F (z - HahnSeries.C (k : ℂ)) / F z).coeff 1 =
      -(k : ℂ) * ∑ i : Fin d,
        (∏ h ∈ Finset.range k, ((μ.betaNumber d i : ℂ) - (h : ℂ))) *
        ∏ j ∈ Finset.univ.erase i, (a i - a j - (k : ℂ)) / (a i - a j) := by
  let a : Fin d → ℂ := fun i => (μ.rowLen i : ℂ) - ((i.val + 1 : ℕ) : ℂ)
  have ha : Function.Injective a := by
    intro i j hij
    by_contra hne
    exact shiftedRows_sub_ne_zero μ d i j hne (sub_eq_zero.mpr hij)
  dsimp only
  rw [padding_laurent_cancel]
  change ((∏ h ∈ Finset.range k, (infinityZ + HahnSeries.C ((d : ℂ) - (h : ℂ)))) *
      ∏ i : Fin d, (infinityZ - HahnSeries.C (a i + (k : ℂ))) /
        (infinityZ - HahnSeries.C (a i))).coeff 1 = _
  rw [residue_to_laurent a ha k]
  apply congrArg (fun c : ℂ => -(k : ℂ) * c)
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply Finset.prod_congr rfl
  intro h hh
  rw [betaNumber_cast_shifted]

end KempFrobenius

namespace KempFrobenius

/- Integration of the independently checked coefficient and determinant
calculations. The natural guarded entry and the integer guarded entry agree
only after checking the sign; in particular a negative factorial never becomes
0!. The row update is taken in ℤ before applying the reciprocal factorial. -/
lemma invFactorialEntry_eq_reciprocal (b s : ℕ) :
    invFactorialEntry b s = reciprocalFactorial (K := ℂ) ((b : ℤ)-(s : ℤ)) := by
  by_cases hs : s ≤ b
  · have he : ((b : ℤ)-(s : ℤ)).toNat = b-s := by omega
    simp [invFactorialEntry, reciprocalFactorial, hs, he, one_div]
  · simp [invFactorialEntry, reciprocalFactorial, hs]

lemma coefficient_matrix_connection {d : ℕ} (β : Fin d → ℕ) :
    Matrix.of (fun r j : Fin d => invFactorialEntry (β r) (d-1-j.val)) =
      coefficientFactorialMatrix (K := ℂ) β := by
  ext r j
  simp only [Matrix.of_apply, coefficientFactorialMatrix_apply,
    invFactorialEntry_eq_reciprocal]

lemma moved_matrix_connection {d : ℕ} (β : Fin d → ℕ) (i : Fin d) (k : ℕ) :
    Matrix.of (fun r j : Fin d =>
      invFactorialEntry (β r) (d-1-j.val + Finsupp.single i k r)) =
      movedCoefficientFactorialMatrix (K := ℂ) β i k := by
  ext r j
  simp only [Matrix.of_apply, movedCoefficientFactorialMatrix_apply,
    invFactorialEntry_eq_reciprocal]
  congr 1
  by_cases hri : r=i
  · subst r
    simp only [Finsupp.single_eq_same, ite_true, Nat.cast_add]
    ring
  · simp [hri]

/-- The actual character and actual complex dimension, with no character
bridge premise, give the moved-determinant ratio. -/
lemma normalized_character_determinant_ratio {n k d : ℕ} (lam : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    (n.descFactorial k : ℂ) *
        (TauCeti.spechtCharValue lam (singleCyclePartition n k hk hkn) : ℂ) /
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℂ) =
      (∑ i : Fin d, (movedCoefficientFactorialMatrix (K := ℂ)
        (fun j : Fin d => (YoungDiagram.ofPartition lam).betaNumber d j) i k).det) /
      (coefficientFactorialMatrix (K := ℂ)
        (fun j : Fin d => (YoungDiagram.ofPartition lam).betaNumber d j)).det := by
  have hdim_ne := complex_dimension_ne_zero lam
  rw [identity_character_factorial_determinant lam hlam,
    coefficient_matrix_connection] at hdim_ne
  have hdet_ne := (mul_ne_zero_iff.mp hdim_ne).2
  rw [singleCycle_character_factorial_determinants lam hlam hk hkn,
    identity_character_factorial_determinant lam hlam]
  simp_rw [coefficient_matrix_connection, moved_matrix_connection]
  have hf : ((n-k).factorial : ℂ) * (n.descFactorial k : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.factorial_mul_descFactorial hkn
  rw [← mul_assoc, mul_comm (n.descFactorial k : ℂ), hf]
  apply (div_eq_div_iff hdim_ne hdet_ne).2
  ring

/-- This is the coordinator's k*t_k=sum D_i, for the reviewed class sum. -/
lemma singleCycle_bead_normalization {n k d : ℕ} (lam : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    let μ := YoungDiagram.ofPartition lam
    let a : Fin d → ℂ := fun i => (μ.rowLen i : ℂ)-((i.val+1 : ℕ) : ℂ)
    (k : ℂ) * (LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam)
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {k}),
        (TauCeti.spechtModuleℂ lam).ρ σ) /
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℂ)) =
      ∑ i : Fin d,
        (∏ h ∈ Finset.range k, ((μ.betaNumber d i : ℂ)-(h : ℂ))) *
        ∏ j ∈ Finset.univ.erase i, (a i-a j-(k : ℂ))/(a i-a j) := by
  dsimp only
  rw [singleCycle_normalization lam hk hkn]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hcancel (N C D : ℂ) : (k : ℂ) * (N/(k : ℂ)*C/D) = N*C/D := by
    field_simp
  rw [hcancel, normalized_character_determinant_ratio lam hlam hk hkn,
    shiftedRow_sum_movedCoefficientFactorialMatrix_ratio]
  apply Finset.sum_congr rfl
  intro i _
  rw [betaNumber_cast_shifted,
    descPochhammer_eval_eq_prod_range]

end KempFrobenius

theorem FrobeniusSingleCycleFormula :
∀ (n : Nat) (lam : Nat.Partition n) (d : Nat),
  YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0 ≤ d →
  ∀ (k : Nat), 2 ≤ k → k ≤ n →
  let S := TauCeti.spechtModuleℂ lam
  let cycleClass : Finset (Equiv.Perm (Fin n)) :=
    Finset.filter
      (fun σ : Equiv.Perm (Fin n) =>
        Equiv.Perm.cycleType σ = ({k} : Multiset Nat))
      (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let T : Module.End Complex S :=
    Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
  let t : Complex :=
    LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
  let a : Fin d → Complex := fun i =>
    (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Complex) -
      ((Fin.val i + 1 : Nat) : Complex)
  let z : LaurentSeries Complex := HahnSeries.single (-1 : Int) (1 : Complex)
  let F : LaurentSeries Complex → LaurentSeries Complex := fun x =>
    Finset.prod (Finset.univ : Finset (Fin d))
      (fun i => (x - HahnSeries.C (a i)) /
        (x + HahnSeries.C ((Fin.val i + 1 : Nat) : Complex)))
  t = -((1 : Complex) / (k : Complex) ^ 2) *
    HahnSeries.coeff
      ((Finset.prod (Finset.range k)
          (fun h => z - HahnSeries.C (h : Complex))) *
        F (z - HahnSeries.C (k : Complex)) / F z)
      (1 : Int) :=
by
  classical
  intro n lam d hd k hk hkn
  dsimp only
  have hcoeff := KempFrobenius.shiftedRows_originalF_coefficient
    (YoungDiagram.ofPartition lam) d k
  have hnorm := KempFrobenius.singleCycle_bead_normalization lam hd hk hkn
  dsimp only at hcoeff hnorm
  rw [hcoeff, ← hnorm]
  have hk' : (k : Complex) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp
#print axioms FrobeniusSingleCycleFormula
#print axioms KempFrobenius.normalized_character_determinant_ratio
#print axioms KempFrobenius.singleCycle_bead_normalization
#print axioms KempFrobenius.singleCycle_character_factorial_determinants
#print axioms KempFrobenius.identity_character_factorial_determinant
#print axioms KempFrobenius.movedCoefficientFactorialMatrix_ratio
#print axioms KempFrobenius.shiftedRows_originalF_coefficient
#print axioms KempFrobenius.partial_fractions_infinity
