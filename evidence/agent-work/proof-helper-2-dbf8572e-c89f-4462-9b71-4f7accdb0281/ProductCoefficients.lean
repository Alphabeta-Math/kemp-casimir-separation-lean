import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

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
