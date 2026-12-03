import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Proofs.FrobeniusSingleCycleFormula

open scoped BigOperators

/- This internal support follows the existing coordinator route for the corrected
§7 identity. The article cites Lassalle instead of giving numbered proof steps
for this classical specialization. We retain FrobeniusSingleCycleFormula as the
sole prerequisite and calculate its degree-four coefficient. Kemp (5.23) is
not used: it omits the empty-partition contribution, which must survive here.
No conditional statement below is asserted as the completed article endpoint. -/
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
the missing coefficient theorem must prove equality to this expression. -/
noncomputable def threeRowCoefficient (μ : YoungDiagram) (d : ℕ) (N : ℂ) : ℂ :=
  let a : ℕ → ℂ := fun r => (μ.rowLen r : ℂ) - ((r+1 : ℕ) : ℂ)
  let i : ℕ → ℂ := fun r => ((r+1 : ℕ) : ℂ)
  (∑ r ∈ Finset.range d,
    (-3*(a r)^3 - (9/2 : ℂ)*(a r)^2 - 6*a r +
      (9/2 : ℂ)*(i r)^2 - 3*(i r)^3 - 6*i r)) + (9/2 : ℂ)*N^2

/-- Checked final connection, conditional only on the exact local coefficient
calculation still to be authored. This lemma is not the article theorem. -/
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

#print axioms KempThirdCycle.shifted_powerSeries_coefficient
#print axioms KempThirdCycle.normalization_of_coefficient
#print axioms KempThirdCycle.coefficient_to_corrected_constant
#print axioms FrobeniusSingleCycleFormula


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

#print axioms KempThirdCycle.mul_coefficients_through_four
#print axioms KempThirdCycle.finite_product_coefficients_through_four
#print axioms KempThirdCycle.fin_product_coefficients_through_four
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

#print axioms KempThirdCycle.rowUnitProduct_coefficients_through_four
