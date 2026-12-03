import Proofs.FrobeniusSingleCycleFormula

/- Provenance and integration for CorrectedThirdCycleClassSumNormalization.
The English endpoint is unchanged. Article section 7 is unnumbered; it cites
Lassalle rather than providing numbered Alphabeta steps for this identity.
The coordinator route is followed: specialize FrobeniusSingleCycleFormula to
k=3, set w=z^-1, compute only degree four, then telescope row polynomials to
cell content squares. The local inverse recurrence replaces any unnecessary
logarithmic calculation at this fixed degree. No substantial route change is made.

Actual supplier: Proofs.FrobeniusSingleCycleFormula.FrobeniusSingleCycleFormula
(the declaration is in the root namespace). Its actual Specht class sum and
trace/dimension conventions agree definitionally with this endpoint. We use
k=3 with 2<=3, the given 3<=n, and d=colLen 0, satisfying the padding bound.
The support proves every ordinary coefficient hypothesis of its adapters.
externalLeanVerifications in context.json is empty; no external verified
endpoint or different-version artifact is assumed.

Internal proofs actually integrated (not external literature proofs):
* previous support: row_content_square, choose_two_complex, padded cell sums,
  coefficient_to_corrected_constant, normalization_of_coefficient, and the
  shifted_powerSeries_coefficient connection;
* proof-helper-1-aceee354-f33f-4c1b-9cac-8c00c7fff0b2/RowCoefficients.lean:
  inverse recurrence, convolution and rowUnit coefficients zero through four;
* proof-helper-2-dbf8572e-c89f-4462-9b71-4f7accdb0281/ProductCoefficients.lean
  and RowUnitProductCheck.lean: finite-product induction including cross terms;
* proof-helper-3-1cbda5b1-3cea-4f37-866d-f2516ed9304c/LaurentIdentity.lean:
  paired-row identity, invertibility and checked Laurent coefficient adapter;
* proof-helper-4-20389c74-06f5-4a0d-992b-a9b037be0628/Assembly.lean:
  falling-unit multiplication and row polynomial assembly.
Those sources and successful axiom logs were inspected under
/home/lazyinspirit/Projects/kemp-casimir-separation-lean/evidence/agent-work/.
They are incorporated as ordinary declarations here, without temporary imports.

Meaningful base-library reuse: PowerSeries.coeff_inv (Inverse), coeff_mul,
coeff_mul_X_pow', coeff_C_mul (Basic), and LaurentSeries.coeff_coe_powerSeries
(LaurentSeries), found in the existing pinned mathlib sources at
https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/RingTheory
(Apache-2.0). No external t3 proof was found or used. The registered project
supplier already provides the required imports; mathlibImports=[] is sufficient.
Lean: leanprover/lean4:v4.36.0-rc2; TauCeti:
b2350004c40546f72a9ed4f47921b94b9517174e (Apache-2.0).

Literature defect and disposition: Kemp (5.23), printed p16/PDF p17,
omits the empty-partition constant and predicts 2 for (2,1) at n=3.
The selected article section 7 and source-status-and-corrections.txt retain
-binomial(n,2); our finite-product cross terms and size conversion retain it.
The internal Diagnostic.lean independently checks content-square sum 2 and
actual class-sum eigenvalue -1 using singleCycle_bead_normalization. Its
successful axiom log was inspected; the exact diagnostic is also checked in
Final.lean. The selected article identity has no mathematical defect.
The final build and axiom receipt are Final.log and BuildReceipt.json in this
workspace. No new prerequisite, statement correction, or unproved bridge is used.
-/

open scoped BigOperators

/- This internal support follows the existing coordinator route for the corrected
§7 identity. The article cites Lassalle instead of giving numbered proof steps
for this classical specialization. We retain FrobeniusSingleCycleFormula as the
sole prerequisite and calculate its degree-four coefficient. Kemp (5.23) is
not used: it omits the empty-partition contribution, which must survive here.
The conditional decomposition lemmas are discharged by threeExpression_coefficient
and the final article theorem; none is used as an unproved dependency. -/
namespace KempThirdCycle

lemma row_content_square (L : ℕ) (r : ℂ) :
    (∑ j ∈ Finset.range L, ((j : ℂ) - r)^2) =
      (L : ℂ)^3 / 3 - (r + 1/2) * (L : ℂ)^2 +
        (r^2 + r + 1/6) * (L : ℂ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma choose_two_complex (n : ℕ) :
    (Nat.choose n 2 : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

/-- Local antidifferencing, with zero-based row coordinate `r`. The row's
shifted coordinate is `L-(r+1)`, so all subtraction takes place in ℂ. -/
lemma row_coefficient_to_contents (L r : ℕ) : (
    let a : ℂ := (L : ℂ) - ((r + 1 : ℕ) : ℂ)
    let i : ℂ := ((r + 1 : ℕ) : ℂ);
    -3*a^3 - (9/2 : ℂ)*a^2 - 6*a + (9/2 : ℂ)*i^2 - 3*i^3 - 6*i =
      -9 * (∑ j ∈ Finset.range L, ((j : ℂ) - (r : ℂ))^2) - (9/2 : ℂ)*(L : ℂ)) := by
  dsimp only
  rw [row_content_square]
  push_cast
  ring

lemma sum_cells_by_rows (μ : YoungDiagram) (d : ℕ) (hd : μ.colLen 0 ≤ d)
    (f : ℕ × ℕ → ℂ) :
    (∑ c ∈ μ.cells, f c) =
      ∑ r ∈ Finset.range d, ∑ j ∈ Finset.range (μ.rowLen r), f (r,j) := by
  classical
  have hf : ∀ c ∈ μ.cells, c.1 ∈ Finset.range d := by
    intro c hc
    apply Finset.mem_range.mpr
    have hh : (c.1, 0) ∈ μ := μ.up_left_mem (le_refl _) (Nat.zero_le _) hc
    exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hh) hd
  rw [← Finset.sum_fiberwise_of_maps_to hf f]
  apply Finset.sum_congr rfl
  intro r hr
  change (∑ c ∈ μ.row r, f c) = _
  rw [YoungDiagram.row_eq_prod, Finset.sum_product]
  simp

lemma sum_row_lengths {n : ℕ} (lam : n.Partition) (d : ℕ)
    (hd : (YoungDiagram.ofPartition lam).colLen 0 ≤ d) :
    (∑ r ∈ Finset.range d, ((YoungDiagram.ofPartition lam).rowLen r : ℂ)) = n := by
  have h := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition lam) hd
  rw [YoungDiagram.card_ofPartition] at h
  exact_mod_cast h.symm

/-- The finite algebra after the coefficient calculation. In particular the
quadratic size term is converted to choose(n,2), not discarded. -/
lemma coefficient_to_corrected_constant {n : ℕ} (lam : n.Partition) (d : ℕ)
    (hd : (YoungDiagram.ofPartition lam).colLen 0 ≤ d) : (
    let μ := YoungDiagram.ofPartition lam
    let a : ℕ → ℂ := fun r => (μ.rowLen r : ℂ) - ((r+1 : ℕ) : ℂ)
    let i : ℕ → ℂ := fun r => ((r+1 : ℕ) : ℂ);
    -(1/9 : ℂ) *
      ((∑ r ∈ Finset.range d,
          (-3*(a r)^3 - (9/2 : ℂ)*(a r)^2 - 6*a r +
            (9/2 : ℂ)*(i r)^2 - 3*(i r)^3 - 6*i r)) + (9/2 : ℂ)*(n : ℂ)^2) =
      (∑ c ∈ μ.cells, ((c.2 : ℂ) - (c.1 : ℂ))^2) - (Nat.choose n 2 : ℂ)) := by
  dsimp only
  simp_rw [row_coefficient_to_contents]
  rw [Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]
  rw [sum_row_lengths lam d hd,
    sum_cells_by_rows (YoungDiagram.ofPartition lam) d hd, choose_two_complex]
  ring


/-- The exact Laurent expression from the registered supplier at k=3. -/
noncomputable def threeExpression (μ : YoungDiagram) (d : ℕ) : LaurentSeries ℂ :=
  let a : Fin d → ℂ := fun i => (μ.rowLen i : ℂ) - ((i.val+1 : ℕ) : ℂ)
  let z : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1
  let F : LaurentSeries ℂ → LaurentSeries ℂ := fun x =>
    ∏ i : Fin d, (x - HahnSeries.C (a i)) /
      (x + HahnSeries.C ((i.val+1 : ℕ) : ℂ))
  (∏ h ∈ Finset.range 3, (z - HahnSeries.C (h : ℂ))) *
    F (z - HahnSeries.C 3) / F z

/-- The targeted finite degree-four coefficient. This is a definition only;
threeExpression_coefficient below proves equality to this expression. -/
noncomputable def threeRowCoefficient (μ : YoungDiagram) (d : ℕ) (N : ℂ) : ℂ :=
  let a : ℕ → ℂ := fun r => (μ.rowLen r : ℂ) - ((r+1 : ℕ) : ℂ)
  let i : ℕ → ℂ := fun r => ((r+1 : ℕ) : ℂ)
  (∑ r ∈ Finset.range d,
    (-3*(a r)^3 - (9/2 : ℂ)*(a r)^2 - 6*a r +
      (9/2 : ℂ)*(i r)^2 - 3*(i r)^3 - 6*i r)) + (9/2 : ℂ)*N^2

/-- Checked final connection, conditional only on the exact local coefficient
calculation discharged by threeExpression_coefficient below. This lemma is not the article theorem. -/
lemma normalization_of_coefficient {n : ℕ} (lam : n.Partition) (hn : 3 ≤ n)
    (d : ℕ) (hd : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (hc : (threeExpression (YoungDiagram.ofPartition lam) d).coeff 1 =
      threeRowCoefficient (YoungDiagram.ofPartition lam) d (n : ℂ)) :
    LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam)
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {3}),
        (TauCeti.spechtModuleℂ lam).ρ σ) /
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℂ) =
      (∑ c ∈ (YoungDiagram.ofPartition lam).cells,
        ((c.2 : ℂ) - (c.1 : ℂ))^2) - (Nat.choose n 2 : ℂ) := by
  classical
  have h := FrobeniusSingleCycleFormula n lam d hd 3 (by omega) hn
  change _ = -(1/(3 : ℂ)^2) *
    (threeExpression (YoungDiagram.ofPartition lam) d).coeff 1 at h
  rw [hc] at h
  norm_num only [show (3 : ℂ)^2 = 9 by norm_num] at h
  rw [h]
  exact coefficient_to_corrected_constant lam d hd


/-- Shared local coefficient interface for the helper round. This is the
single row's unit ratio, after the two linear numerator terms cancel at w. -/
noncomputable def rowUnit (L r : ℂ) : PowerSeries ℂ :=
  1 - PowerSeries.C (3*L) * PowerSeries.X^2 *
    (1 - PowerSeries.C (L-r-1) * PowerSeries.X)⁻¹ *
    (1 - PowerSeries.C (2-r) * PowerSeries.X)⁻¹

noncomputable def rowUnitProduct (μ : YoungDiagram) (d : ℕ) : PowerSeries ℂ :=
  ∏ r : Fin d, rowUnit (μ.rowLen r : ℂ) (r.val : ℂ)

noncomputable def fallingUnit : PowerSeries ℂ :=
  1 - PowerSeries.C 3 * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X^2

lemma shifted_powerSeries_coefficient (P : PowerSeries ℂ) :
    ((HahnSeries.single (-3 : ℤ) 1 : LaurentSeries ℂ) *
      (P : LaurentSeries ℂ)).coeff (1 : ℤ) = PowerSeries.coeff 4 P := by
  change ((HahnSeries.single (-3 : ℤ) 1 : LaurentSeries ℂ) *
    (P : LaurentSeries ℂ)).coeff ((4 : ℕ) + (-3 : ℤ)) = _
  rw [HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries]

end KempThirdCycle


/- Internal helpers for CorrectedThirdCycleClassSumNormalization, following the
existing Frobenius degree-four route for the corrected identity in article §7.
There are no numbered proof steps for this specialization. No new prerequisite
or character formula is introduced here. -/
namespace KempThirdCycle

open PowerSeries

lemma linear_inv_coeff_zero (a : ℂ) :
    coeff 0 ((1 - C a * X : PowerSeries ℂ)⁻¹) = 1 := by
  rw [coeff_inv]
  simp

lemma linear_inv_coeff_one (a : ℂ) :
    coeff 1 ((1 - C a * X : PowerSeries ℂ)⁻¹) = a := by
  rw [coeff_inv]
  simp [Finset.Nat.antidiagonal_succ,
    coeff_mul, coeff_C, coeff_X, coeff_one, linear_inv_coeff_zero]

lemma linear_inv_coeff_two (a : ℂ) :
    coeff 2 ((1 - C a * X : PowerSeries ℂ)⁻¹) = a^2 := by
  rw [coeff_inv]
  simp [Finset.Nat.antidiagonal_succ,
    coeff_mul, coeff_C, coeff_X, coeff_one,
    linear_inv_coeff_zero, linear_inv_coeff_one, pow_two]

lemma two_linear_inv_coeff_zero (a b : ℂ) :
    coeff 0 ((1 - C a * X : PowerSeries ℂ)⁻¹ * (1 - C b * X)⁻¹) = 1 := by
  simp [coeff_mul, linear_inv_coeff_zero]

lemma two_linear_inv_coeff_one (a b : ℂ) :
    coeff 1 ((1 - C a * X : PowerSeries ℂ)⁻¹ * (1 - C b * X)⁻¹) = a+b := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ,
    linear_inv_coeff_zero, linear_inv_coeff_one, add_comm]

lemma two_linear_inv_coeff_two (a b : ℂ) :
    coeff 2 ((1 - C a * X : PowerSeries ℂ)⁻¹ * (1 - C b * X)⁻¹) =
      a^2 + a*b + b^2 := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ,
    linear_inv_coeff_zero, linear_inv_coeff_one, linear_inv_coeff_two]
  ring

/-- Move the degree-two factor to the right before taking any coefficients. -/
lemma rowUnit_eq_shift (L r : ℂ) : rowUnit L r =
    1 - C (3*L) *
      ((1 - C (L-r-1) * X : PowerSeries ℂ)⁻¹ *
        (1 - C (2-r) * X)⁻¹) * X^2 := by
  unfold rowUnit
  ring

lemma rowUnit_coeff_zero (L r : ℂ) : coeff 0 (rowUnit L r) = 1 := by
  rw [rowUnit_eq_shift]
  simp

lemma rowUnit_coeff_one (L r : ℂ) : coeff 1 (rowUnit L r) = 0 := by
  rw [rowUnit_eq_shift]
  simp [coeff_mul_X_pow', coeff_one]

lemma rowUnit_coeff_two (L r : ℂ) : coeff 2 (rowUnit L r) = -3*L := by
  rw [rowUnit_eq_shift]
  rw [map_sub, coeff_mul_X_pow']
  norm_num only [coeff_one]
  rw [coeff_C_mul, two_linear_inv_coeff_zero]
  simp only [ite_false, ite_true]
  ring

lemma rowUnit_coeff_three (L r : ℂ) :
    coeff 3 (rowUnit L r) = -3*L*((L-r-1)+(2-r)) := by
  rw [rowUnit_eq_shift]
  rw [map_sub, coeff_mul_X_pow']
  norm_num only [coeff_one]
  rw [coeff_C_mul, two_linear_inv_coeff_one]
  simp only [ite_false, ite_true]
  ring

lemma rowUnit_coeff_four (L r : ℂ) :
    coeff 4 (rowUnit L r) =
      -3*L*((L-r-1)^2+(L-r-1)*(2-r)+(2-r)^2) := by
  rw [rowUnit_eq_shift]
  rw [map_sub, coeff_mul_X_pow']
  norm_num only [coeff_one]
  rw [coeff_C_mul, two_linear_inv_coeff_two]
  simp only [ite_false, ite_true]
  ring

end KempThirdCycle



open scoped BigOperators

namespace KempThirdCycle

/-- Degree-four convolution when both linear coefficients vanish. -/
lemma mul_coefficients_through_four (p q : PowerSeries ℂ)
    (hp0 : PowerSeries.coeff 0 p = 1) (hq0 : PowerSeries.coeff 0 q = 1)
    (hp1 : PowerSeries.coeff 1 p = 0) (hq1 : PowerSeries.coeff 1 q = 0) :
    PowerSeries.coeff 0 (p*q) = 1 ∧
    PowerSeries.coeff 1 (p*q) = 0 ∧
    PowerSeries.coeff 2 (p*q) = PowerSeries.coeff 2 p + PowerSeries.coeff 2 q ∧
    PowerSeries.coeff 3 (p*q) = PowerSeries.coeff 3 p + PowerSeries.coeff 3 q ∧
    PowerSeries.coeff 4 (p*q) = PowerSeries.coeff 4 p + PowerSeries.coeff 4 q +
      PowerSeries.coeff 2 p * PowerSeries.coeff 2 q := by
  have h0 : Finset.HasAntidiagonal.antidiagonal 0 = {(0,0)} := rfl
  have h1 : Finset.HasAntidiagonal.antidiagonal 1 = {(0,1),(1,0)} := rfl
  have h2 : Finset.HasAntidiagonal.antidiagonal 2 = {(0,2),(1,1),(2,0)} := rfl
  have h3 : Finset.HasAntidiagonal.antidiagonal 3 = {(0,3),(1,2),(2,1),(3,0)} := rfl
  have h4 : Finset.HasAntidiagonal.antidiagonal 4 = {(0,4),(1,3),(2,2),(3,1),(4,0)} := rfl
  simp [PowerSeries.coeff_mul, h0, h1, h2, h3, h4, hp0, hq0, hp1, hq1,
    add_comm, add_left_comm, add_assoc]

/-- Symbolic finite-product coefficients; no row or partition is expanded. -/
lemma finite_product_coefficients_through_four {ι : Type*} (s : Finset ι)
    (L : ι → ℂ) (f : ι → PowerSeries ℂ)
    (h0 : ∀ i ∈ s, PowerSeries.coeff 0 (f i) = 1)
    (h1 : ∀ i ∈ s, PowerSeries.coeff 1 (f i) = 0)
    (h2 : ∀ i ∈ s, PowerSeries.coeff 2 (f i) = -3 * L i) :
    PowerSeries.coeff 0 (∏ i ∈ s, f i) = 1 ∧
    PowerSeries.coeff 1 (∏ i ∈ s, f i) = 0 ∧
    PowerSeries.coeff 2 (∏ i ∈ s, f i) = -3 * ∑ i ∈ s, L i ∧
    PowerSeries.coeff 3 (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.coeff 3 (f i) ∧
    PowerSeries.coeff 4 (∏ i ∈ s, f i) =
      (∑ i ∈ s, PowerSeries.coeff 4 (f i)) +
      (9/2 : ℂ) * ((∑ i ∈ s, L i)^2 - ∑ i ∈ s, (L i)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs0 : ∀ i ∈ s, PowerSeries.coeff 0 (f i) = 1 :=
      fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, PowerSeries.coeff 1 (f i) = 0 :=
      fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hs2 : ∀ i ∈ s, PowerSeries.coeff 2 (f i) = -3 * L i :=
      fun i hi => h2 i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih0, ih1, ih2, ih3, ih4⟩ := ih hs0 hs1 hs2
    obtain ⟨hm0, hm1, hm2, hm3, hm4⟩ := mul_coefficients_through_four
      (f a) (∏ i ∈ s, f i) (h0 a (Finset.mem_insert_self a s)) ih0
      (h1 a (Finset.mem_insert_self a s)) ih1
    rw [Finset.prod_insert ha]
    refine ⟨hm0, hm1, ?_, ?_, ?_⟩
    · rw [hm2, h2 a (Finset.mem_insert_self a s), ih2, Finset.sum_insert ha]
      ring
    · rw [hm3, ih3, Finset.sum_insert ha]
    · rw [hm4, h2 a (Finset.mem_insert_self a s), ih2, ih4]
      simp only [Finset.sum_insert ha]
      ring

/-- The same interface directly matching a product over `Fin d`. -/
lemma fin_product_coefficients_through_four (d : ℕ) (L : Fin d → ℂ)
    (f : Fin d → PowerSeries ℂ)
    (h0 : ∀ i, PowerSeries.coeff 0 (f i) = 1)
    (h1 : ∀ i, PowerSeries.coeff 1 (f i) = 0)
    (h2 : ∀ i, PowerSeries.coeff 2 (f i) = -3 * L i) :
    PowerSeries.coeff 0 (∏ i, f i) = 1 ∧
    PowerSeries.coeff 1 (∏ i, f i) = 0 ∧
    PowerSeries.coeff 2 (∏ i, f i) = -3 * ∑ i, L i ∧
    PowerSeries.coeff 3 (∏ i, f i) = ∑ i, PowerSeries.coeff 3 (f i) ∧
    PowerSeries.coeff 4 (∏ i, f i) = (∑ i, PowerSeries.coeff 4 (f i)) +
      (9/2 : ℂ) * ((∑ i, L i)^2 - ∑ i, (L i)^2) := by
  exact finite_product_coefficients_through_four Finset.univ L f
    (fun i _ => h0 i) (fun i _ => h1 i) (fun i _ => h2 i)

end KempThirdCycle


namespace KempThirdCycle

/-- Instantiation of the symbolic product calculation for the existing row units.
The three single-row hypotheses are supplied by the independent row calculation. -/
lemma rowUnitProduct_coefficients_through_four (μ : YoungDiagram) (d : ℕ)
    (h0 : ∀ r : Fin d,
      PowerSeries.coeff 0 (rowUnit (μ.rowLen r : ℂ) (r.val : ℂ)) = 1)
    (h1 : ∀ r : Fin d,
      PowerSeries.coeff 1 (rowUnit (μ.rowLen r : ℂ) (r.val : ℂ)) = 0)
    (h2 : ∀ r : Fin d,
      PowerSeries.coeff 2 (rowUnit (μ.rowLen r : ℂ) (r.val : ℂ)) =
        -3 * (μ.rowLen r : ℂ)) :
    PowerSeries.coeff 0 (rowUnitProduct μ d) = 1 ∧
    PowerSeries.coeff 1 (rowUnitProduct μ d) = 0 ∧
    PowerSeries.coeff 2 (rowUnitProduct μ d) =
      -3 * ∑ r : Fin d, (μ.rowLen r : ℂ) ∧
    PowerSeries.coeff 3 (rowUnitProduct μ d) =
      ∑ r : Fin d, PowerSeries.coeff 3 (rowUnit (μ.rowLen r : ℂ) (r.val : ℂ)) ∧
    PowerSeries.coeff 4 (rowUnitProduct μ d) =
      (∑ r : Fin d, PowerSeries.coeff 4 (rowUnit (μ.rowLen r : ℂ) (r.val : ℂ))) +
      (9/2 : ℂ) * ((∑ r : Fin d, (μ.rowLen r : ℂ))^2 -
        ∑ r : Fin d, (μ.rowLen r : ℂ)^2) := by
  exact fin_product_coefficients_through_four d
    (fun r => (μ.rowLen r : ℂ))
    (fun r => rowUnit (μ.rowLen r : ℂ) (r.val : ℂ)) h0 h1 h2

end KempThirdCycle



open scoped BigOperators
namespace KempThirdCycle

/- Internal algebra for CorrectedThirdCycleClassSumNormalization, retaining the
existing FrobeniusSingleCycleFormula route. This is the exact w = z⁻¹ change of
variable, not a character theorem or a coefficient calculation. The article's
§7 correction is unnumbered; no numbered Alphabeta proof steps apply here.
The paired factors are simplified together so the linear term cancels.
No new prerequisite, padding assumption, or representation-theoretic hypothesis
is introduced. Definitions threeExpression, rowUnit, rowUnitProduct and
fallingUnit come unchanged from the supplied Support.lean. -/

noncomputable def linearUnit (c : ℂ) : PowerSeries ℂ :=
  1 - PowerSeries.C c * PowerSeries.X

lemma linearUnit_constantCoeff (c : ℂ) :
    PowerSeries.constantCoeff (linearUnit c) = 1 := by
  simp [linearUnit]

lemma linearUnit_isUnit (c : ℂ) : IsUnit (linearUnit c) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, linearUnit_constantCoeff]
  exact isUnit_one

lemma coe_inv_of_constantCoeff_ne_zero (P : PowerSeries ℂ)
    (hP : PowerSeries.constantCoeff P ≠ 0) :
    ((P⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) = (P : LaurentSeries ℂ)⁻¹ := by
  have hm : (P : LaurentSeries ℂ) * ((P⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) = 1 := by
    rw [← PowerSeries.coe_mul, PowerSeries.mul_inv_cancel P hP, PowerSeries.coe_one]
  exact eq_inv_of_mul_eq_one_right hm

lemma coe_linearUnit_ne_zero (c : ℂ) :
    (linearUnit c : LaurentSeries ℂ) ≠ 0 := by
  intro h
  have hp : linearUnit c = 0 := HahnSeries.ofPowerSeries_injective (h.trans PowerSeries.coe_zero.symm)
  have hc := congrArg PowerSeries.constantCoeff hp
  simp [linearUnit] at hc

lemma coe_linearUnit_inv (c : ℂ) :
    (((linearUnit c)⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) =
      (linearUnit c : LaurentSeries ℂ)⁻¹ :=
  coe_inv_of_constantCoeff_ne_zero _ (by rw [linearUnit_constantCoeff]; exact one_ne_zero)

noncomputable def changeZ : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1
noncomputable def changeW : LaurentSeries ℂ := (PowerSeries.X : PowerSeries ℂ)

lemma changeZ_mul_changeW : changeZ * changeW = 1 := by
  simp [changeZ, changeW, HahnSeries.single_mul_single]

lemma changeZ_ne_zero : changeZ ≠ 0 := by
  intro h
  have hh := changeZ_mul_changeW
  rw [h, zero_mul] at hh
  exact zero_ne_one hh

lemma factor_linear (c : ℂ) :
    changeZ - HahnSeries.C c = changeZ * (linearUnit c : LaurentSeries ℂ) := by
  simp only [linearUnit, PowerSeries.coe_sub, PowerSeries.coe_one,
    PowerSeries.coe_mul, PowerSeries.coe_C]
  change changeZ - HahnSeries.C c = changeZ * (1 - HahnSeries.C c * changeW)
  calc
    _ = changeZ - HahnSeries.C c * (changeZ * changeW) := by rw [changeZ_mul_changeW, mul_one]
    _ = _ := by ring

lemma quotient_linear (a b : ℂ) :
    (changeZ - HahnSeries.C a) / (changeZ - HahnSeries.C b) =
      (linearUnit a : LaurentSeries ℂ) / (linearUnit b : LaurentSeries ℂ) := by
  rw [factor_linear, factor_linear, mul_div_mul_left _ _ changeZ_ne_zero]

lemma rowUnit_as_quotient (L r : ℂ) :
    (rowUnit L r : LaurentSeries ℂ) =
      ((linearUnit (L-r+2) : LaurentSeries ℂ) * (linearUnit (-r-1) : LaurentSeries ℂ)) /
      ((linearUnit (L-r-1) : LaurentSeries ℂ) * (linearUnit (2-r) : LaurentSeries ℂ)) := by
  have hA := coe_linearUnit_ne_zero (L-r-1)
  have hB := coe_linearUnit_ne_zero (2-r)
  simp only [rowUnit, PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul,
    PowerSeries.coe_pow, PowerSeries.coe_C]
  change 1 - HahnSeries.C (3*L) * changeW^2 *
    (((linearUnit (L-r-1))⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) *
    (((linearUnit (2-r))⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) = _
  rw [coe_linearUnit_inv, coe_linearUnit_inv]
  apply (eq_div_iff (mul_ne_zero hA hB)).mpr
  field_simp
  simp only [linearUnit, PowerSeries.coe_sub, PowerSeries.coe_one,
    PowerSeries.coe_mul, PowerSeries.coe_C]
  simp only [map_sub, map_add, map_mul, map_ofNat, map_one, map_neg]
  change _ = (1 - (HahnSeries.C L - HahnSeries.C r + 2) * changeW) *
    (1 - (-HahnSeries.C r - 1) * changeW)
  dsimp only [changeW]
  ring

lemma paired_row (L r : ℂ) :
    ((changeZ - HahnSeries.C 3 - HahnSeries.C (L-r-1)) /
      (changeZ - HahnSeries.C 3 + HahnSeries.C (r+1))) /
    ((changeZ - HahnSeries.C (L-r-1)) / (changeZ + HahnSeries.C (r+1))) =
      (rowUnit L r : LaurentSeries ℂ) := by
  have hn : changeZ - HahnSeries.C 3 - HahnSeries.C (L-r-1) =
      changeZ - HahnSeries.C (L-r+2) := by
    simp only [map_sub, map_add, map_ofNat, map_one]
    ring
  have hd : changeZ - HahnSeries.C 3 + HahnSeries.C (r+1) =
      changeZ - HahnSeries.C (2-r) := by
    simp only [map_sub, map_add, map_ofNat, map_one]
    ring
  have hu : changeZ + HahnSeries.C (r+1) =
      changeZ - HahnSeries.C (-r-1) := by
    simp only [map_sub, map_neg, map_one, map_add]
    ring
  rw [hn, hd, hu, quotient_linear, quotient_linear, rowUnit_as_quotient]
  rw [div_div_div_eq, mul_comm (linearUnit (2-r) : LaurentSeries ℂ)]

lemma falling_as_powerSeries :
    (∏ h ∈ Finset.range 3, (changeZ - HahnSeries.C (h : ℂ))) =
      (HahnSeries.single (-3 : ℤ) 1 : LaurentSeries ℂ) *
        (fallingUnit : LaurentSeries ℂ) := by
  have hz3 : changeZ^3 = (HahnSeries.single (-3 : ℤ) 1 : LaurentSeries ℂ) := by
    norm_num [changeZ, HahnSeries.single_pow]
  norm_num [Finset.prod_range_succ]
  change changeZ * (changeZ - HahnSeries.C 1) * (changeZ - HahnSeries.C 2) = _
  rw [factor_linear, factor_linear]
  rw [← hz3]
  simp only [linearUnit, fallingUnit, PowerSeries.coe_sub, PowerSeries.coe_add,
    PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_pow]
  simp only [map_ofNat, map_one]
  ring

lemma threeExpression_as_powerSeries (μ : YoungDiagram) (d : ℕ) :
    threeExpression μ d =
      (HahnSeries.single (-3 : ℤ) (1 : ℂ) : LaurentSeries ℂ) *
        ((fallingUnit * rowUnitProduct μ d : PowerSeries ℂ) : LaurentSeries ℂ) := by
  classical
  let A : Fin d → LaurentSeries ℂ := fun i =>
    (changeZ - HahnSeries.C 3 - HahnSeries.C ((μ.rowLen i : ℂ) - ((i.val+1 : ℕ) : ℂ))) /
    (changeZ - HahnSeries.C 3 + HahnSeries.C ((i.val+1 : ℕ) : ℂ))
  let B : Fin d → LaurentSeries ℂ := fun i =>
    (changeZ - HahnSeries.C ((μ.rowLen i : ℂ) - ((i.val+1 : ℕ) : ℂ))) /
    (changeZ + HahnSeries.C ((i.val+1 : ℕ) : ℂ))
  have hr (i : Fin d) : A i / B i =
      (rowUnit (μ.rowLen i : ℂ) (i.val : ℂ) : LaurentSeries ℂ) := by
    dsimp only [A, B]
    have he : (μ.rowLen i : ℂ) - ((i.val+1 : ℕ) : ℂ) =
        (μ.rowLen i : ℂ) - (i.val : ℂ) - 1 := by push_cast; ring
    rw [he]
    simpa only [Nat.cast_add, Nat.cast_one] using paired_row (μ.rowLen i : ℂ) (i.val : ℂ)
  change (∏ h ∈ Finset.range 3, (changeZ - HahnSeries.C (h : ℂ))) *
    (∏ i, A i) / (∏ i, B i) = _
  rw [mul_div_assoc, ← Finset.prod_div_distrib]
  simp_rw [hr]
  rw [falling_as_powerSeries, PowerSeries.coe_mul, mul_assoc]
  simp only [rowUnitProduct, map_prod]

/-- Adapter for the independent degree-four calculation. -/
lemma threeExpression_coefficient_as_powerSeries (μ : YoungDiagram) (d : ℕ) :
    (threeExpression μ d).coeff (1 : ℤ) =
      PowerSeries.coeff 4 (fallingUnit * rowUnitProduct μ d) := by
  rw [threeExpression_as_powerSeries]
  exact shifted_powerSeries_coefficient _

end KempThirdCycle





open scoped BigOperators

namespace KempThirdCycle

/-- Multiplication by the falling unit only needs the coefficients 2, 3, 4. -/
lemma fallingUnit_coeff_four (Q : PowerSeries ℂ) :
    PowerSeries.coeff 4 (fallingUnit * Q) =
      PowerSeries.coeff 4 Q - 3 * PowerSeries.coeff 3 Q +
        2 * PowerSeries.coeff 2 Q := by
  unfold fallingUnit
  rw [add_mul, sub_mul, one_mul]
  simp only [map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_succ_X_mul,
    show (4 : ℕ) = 2 + 2 from rfl, PowerSeries.coeff_X_pow_mul]

/-- Pointwise symbolic row algebra; all subtraction is in ℂ. -/
lemma coefficient_row_algebra (L r : ℂ) : (
    let a := L-r-1;
    let b := 2-r;
    -3*L*(a^2+a*b+b^2) - 3*(-3*L*(a+b)) + 2*(-3*L) - (9/2 : ℂ)*L^2 =
      -3*a^3 - (9/2 : ℂ)*a^2 - 6*a +
        (9/2 : ℂ)*(r+1)^2 - 3*(r+1)^3 - 6*(r+1)) := by
  dsimp only
  ring

lemma threeRowCoefficient_expansion (μ : YoungDiagram) (d : ℕ) (N : ℂ) :
    threeRowCoefficient μ d N =
      (∑ r ∈ Finset.range d,
        let a : ℂ := (μ.rowLen r : ℂ) - (r : ℂ) - 1;
        -3*a^3 - (9/2 : ℂ)*a^2 - 6*a +
          (9/2 : ℂ)*((r : ℂ)+1)^2 - 3*((r : ℂ)+1)^3 - 6*((r : ℂ)+1)) +
      (9/2 : ℂ)*N^2 := by
  dsimp only [threeRowCoefficient]
  apply congrArg (fun x : ℂ => x + (9/2 : ℂ)*N^2)
  apply Finset.sum_congr rfl
  intro r _
  push_cast
  ring

/-- Assembly of the prospective row-product coefficients. These are ordinary
hypotheses, not axioms or the final unconditional article endpoint. -/
lemma coefficient_assembly {n : ℕ} (lam : n.Partition) (d : ℕ)
    (hd : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (_hc0 : PowerSeries.coeff 0 (rowUnitProduct (YoungDiagram.ofPartition lam) d) = 1)
    (_hc1 : PowerSeries.coeff 1 (rowUnitProduct (YoungDiagram.ofPartition lam) d) = 0)
    (hc2 : PowerSeries.coeff 2 (rowUnitProduct (YoungDiagram.ofPartition lam) d) =
      -3 * (n : ℂ))
    (hc3 : PowerSeries.coeff 3 (rowUnitProduct (YoungDiagram.ofPartition lam) d) =
      ∑ r : Fin d, -3 * ((YoungDiagram.ofPartition lam).rowLen r : ℂ) *
        ((((YoungDiagram.ofPartition lam).rowLen r : ℂ) - (r.val : ℂ) - 1) +
          (2 - (r.val : ℂ))))
    (hc4 : PowerSeries.coeff 4 (rowUnitProduct (YoungDiagram.ofPartition lam) d) =
      (∑ r : Fin d, -3 * ((YoungDiagram.ofPartition lam).rowLen r : ℂ) *
        ((((YoungDiagram.ofPartition lam).rowLen r : ℂ) - (r.val : ℂ) - 1)^2 +
          (((YoungDiagram.ofPartition lam).rowLen r : ℂ) - (r.val : ℂ) - 1) *
            (2 - (r.val : ℂ)) + (2 - (r.val : ℂ))^2)) +
      (9/2 : ℂ) * ((n : ℂ)^2 -
        ∑ r : Fin d, ((YoungDiagram.ofPartition lam).rowLen r : ℂ)^2)) :
    PowerSeries.coeff 4 (fallingUnit * rowUnitProduct (YoungDiagram.ofPartition lam) d) =
      threeRowCoefficient (YoungDiagram.ofPartition lam) d (n : ℂ) := by
  rw [fallingUnit_coeff_four, hc2, hc3, hc4]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => -3 * ((YoungDiagram.ofPartition lam).rowLen r : ℂ) *
    ((((YoungDiagram.ofPartition lam).rowLen r : ℂ) - (r : ℂ) - 1)^2 +
    (((YoungDiagram.ofPartition lam).rowLen r : ℂ) - (r : ℂ) - 1) * (2 - (r : ℂ)) + (2 - (r : ℂ))^2)),
    Fin.sum_univ_eq_sum_range (fun r : ℕ => ((YoungDiagram.ofPartition lam).rowLen r : ℂ)^2),
    Fin.sum_univ_eq_sum_range (fun r : ℕ => -3 * ((YoungDiagram.ofPartition lam).rowLen r : ℂ) *
    ((((YoungDiagram.ofPartition lam).rowLen r : ℂ) - (r : ℂ) - 1) + (2 - (r : ℂ))))]
  have hsize := sum_row_lengths lam d hd
  let μ := YoungDiagram.ofPartition lam
  let L : ℕ → ℂ := fun r => (μ.rowLen r : ℂ)
  let a : ℕ → ℂ := fun r => L r - (r : ℂ) - 1
  let b : ℕ → ℂ := fun r => 2 - (r : ℂ)
  change (∑ r ∈ Finset.range d, -3*L r*((a r)^2+a r*b r+(b r)^2)) +
    (9/2 : ℂ)*((n : ℂ)^2-∑ r ∈ Finset.range d, (L r)^2) -
    3*(∑ r ∈ Finset.range d, -3*L r*(a r+b r)) + 2*(-3*(n : ℂ)) = _
  have hrow : (∑ r ∈ Finset.range d,
      (-3*L r*((a r)^2+a r*b r+(b r)^2) - 3*(-3*L r*(a r+b r)) +
        2*(-3*L r) - (9/2 : ℂ)*(L r)^2)) =
      ∑ r ∈ Finset.range d,
        (-3*(a r)^3 - (9/2 : ℂ)*(a r)^2 - 6*a r +
          (9/2 : ℂ)*((r : ℂ)+1)^2 - 3*((r : ℂ)+1)^3 - 6*((r : ℂ)+1)) := by
    apply Finset.sum_congr rfl
    intro r _
    exact coefficient_row_algebra (L r) (r : ℂ)
  have htotal : (∑ r ∈ Finset.range d, L r) = (n : ℂ) := hsize
  rw [threeRowCoefficient_expansion]
  change _ = (∑ r ∈ Finset.range d,
    (-3*(a r)^3 - (9/2 : ℂ)*(a r)^2 - 6*a r +
      (9/2 : ℂ)*((r : ℂ)+1)^2 - 3*((r : ℂ)+1)^3 - 6*((r : ℂ)+1))) +
      (9/2 : ℂ)*(n : ℂ)^2
  rw [← hrow]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [htotal]
  ring

end KempThirdCycle


namespace KempThirdCycle

/-- Close all conditional helper interfaces with the actual row coefficients.
The finite product retains its quadratic cross terms; the assembly retains the
empty-partition contribution. This specializes the registered Frobenius formula
at k=3, following the coordinator's route without a new prerequisite. -/
lemma threeExpression_coefficient {n : ℕ} (lam : n.Partition) (d : ℕ)
    (hd : (YoungDiagram.ofPartition lam).colLen 0 ≤ d) :
    (threeExpression (YoungDiagram.ofPartition lam) d).coeff (1 : ℤ) =
      threeRowCoefficient (YoungDiagram.ofPartition lam) d (n : ℂ) := by
  let μ := YoungDiagram.ofPartition lam
  obtain ⟨h0, h1, h2, h3, h4⟩ := rowUnitProduct_coefficients_through_four μ d
    (fun r => rowUnit_coeff_zero _ _)
    (fun r => rowUnit_coeff_one _ _)
    (fun r => rowUnit_coeff_two _ _)
  have hsize : (∑ r : Fin d, (μ.rowLen r : ℂ)) = (n : ℂ) := by
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => (μ.rowLen r : ℂ))]
    exact sum_row_lengths lam d hd
  rw [hsize] at h2 h4
  simp_rw [rowUnit_coeff_three] at h3
  simp_rw [rowUnit_coeff_four] at h4
  rw [threeExpression_coefficient_as_powerSeries]
  exact coefficient_assembly lam d hd h0 h1 h2 h3 h4

end KempThirdCycle

theorem CorrectedThirdCycleClassSumNormalization : (
∀ (n : Nat) (lam : Nat.Partition n), 3 ≤ n →
  let S := TauCeti.spechtModuleℂ lam
  let cycleClass : Finset (Equiv.Perm (Fin n)) :=
    Finset.filter
      (fun σ : Equiv.Perm (Fin n) =>
        Equiv.Perm.cycleType σ = ({3} : Multiset Nat))
      (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let T : Module.End Complex S :=
    Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
  let t : Complex :=
    LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
  t =
    Finset.sum (YoungDiagram.cells (YoungDiagram.ofPartition lam))
      (fun c : Nat × Nat => (((Prod.snd c : Nat) : Complex) - ((Prod.fst c : Nat) : Complex)) ^ 2) -
    (Nat.choose n 2 : Complex)
) := by
  classical
  intro n lam hn
  dsimp only
  let d := (YoungDiagram.ofPartition lam).colLen 0
  exact KempThirdCycle.normalization_of_coefficient lam hn d (le_refl _)
    (KempThirdCycle.threeExpression_coefficient lam d (le_refl _))

#print axioms CorrectedThirdCycleClassSumNormalization
#print axioms KempThirdCycle.threeExpression_coefficient


open scoped BigOperators
namespace KempThirdCycle

def diagnosticRows : Fin 2 → ℕ := ![2, 1]
lemma diagnosticRows_antitone : Antitone diagnosticRows := by decide

def diagnosticDiagram : YoungDiagram :=
  YoungDiagram.ofRowLensFin diagnosticRows diagnosticRows_antitone

lemma diagnostic_card : diagnosticDiagram.card = 3 := by
  simp [diagnosticDiagram, Fin.sum_univ_two, diagnosticRows]

def diagnosticPartition : Nat.Partition 3 := diagnosticDiagram.toPartition diagnostic_card

lemma diagnostic_diagram : YoungDiagram.ofPartition diagnosticPartition = diagnosticDiagram :=
  YoungDiagram.ofPartition_toPartition diagnostic_card

lemma diagnostic_parts : diagnosticPartition.parts = ({2, 1} : Multiset ℕ) := by
  change (diagnosticDiagram.rowLens : Multiset ℕ) = _
  have h : diagnosticDiagram.rowLens = [2,1] := by
    exact YoungDiagram.rowLens_ofRowLens_eq_self
      (w := List.ofFn diagnosticRows) (hw := diagnosticRows_antitone.sortedGE_ofFn)
      (by norm_num [diagnosticRows, List.ofFn_succ])
  rw [h]
  rfl

lemma diagnostic_row_zero : diagnosticDiagram.rowLen 0 = 2 :=
  YoungDiagram.rowLen_ofRowLensFin diagnosticRows diagnosticRows_antitone (0 : Fin 2)

lemma diagnostic_row_one : diagnosticDiagram.rowLen 1 = 1 :=
  YoungDiagram.rowLen_ofRowLensFin diagnosticRows diagnosticRows_antitone (1 : Fin 2)

lemma diagnostic_height : diagnosticDiagram.colLen 0 ≤ 2 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le diagnosticRows diagnosticRows_antitone

lemma diagnostic_content_square :
    (∑ c ∈ (YoungDiagram.ofPartition diagnosticPartition).cells,
      ((c.2 : ℂ) - (c.1 : ℂ))^2) = 2 := by
  rw [diagnostic_diagram, sum_cells_by_rows diagnosticDiagram 2 diagnostic_height]
  norm_num [Finset.sum_range_succ, diagnostic_row_zero, diagnostic_row_one]

/-- The actual class-sum trace/dimension ratio, obtained directly from the
registered bead-normalization theorem, independently of the conditional assembly. -/
lemma diagnostic_eigenvalue :
    LinearMap.trace ℂ (TauCeti.spechtModuleℂ diagnosticPartition)
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ.cycleType = {3}),
        (TauCeti.spechtModuleℂ diagnosticPartition).ρ σ) /
        (Module.finrank ℂ (TauCeti.spechtModuleℂ diagnosticPartition) : ℂ) = -1 := by
  classical
  have hd : (YoungDiagram.ofPartition diagnosticPartition).colLen 0 ≤ 2 := by
    rw [diagnostic_diagram]
    exact diagnostic_height
  have h := KempFrobenius.singleCycle_bead_normalization diagnosticPartition hd
    (show 2 ≤ 3 by decide) (show 3 ≤ 3 by decide)
  dsimp only at h
  rw [diagnostic_diagram] at h
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hbead : (∑ i : Fin 2,
      (∏ h ∈ Finset.range 3, ((diagnosticDiagram.betaNumber 2 i : ℂ)-(h : ℂ))) *
      ∏ j ∈ Finset.univ.erase i,
        (((diagnosticDiagram.rowLen i : ℂ)-((i.val+1 : ℕ) : ℂ)) -
          ((diagnosticDiagram.rowLen j : ℂ)-((j.val+1 : ℕ) : ℂ)) - 3) /
        (((diagnosticDiagram.rowLen i : ℂ)-((i.val+1 : ℕ) : ℂ)) -
          ((diagnosticDiagram.rowLen j : ℂ)-((j.val+1 : ℕ) : ℂ)))) = -3 := by
    rw [Fin.sum_univ_two, he0, he1]
    norm_num [YoungDiagram.betaNumber, diagnostic_row_zero, diagnostic_row_one,
      Finset.prod_range_succ]
  simp only [Nat.cast_ofNat] at h
  rw [hbead] at h
  linear_combination (1/3 : ℂ) * h

end KempThirdCycle
#print axioms KempThirdCycle.diagnostic_parts
#print axioms KempThirdCycle.diagnostic_content_square
#print axioms KempThirdCycle.diagnostic_eigenvalue
