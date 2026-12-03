import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.List.SignVariations
import Mathlib.Tactic

open MeasureTheory
open scoped Interval

namespace KempMoment

theorem power_sums_translate
    (binomial : ∀ (x y : Real) (n : Nat), (x + y) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : Real) * x ^ k * y ^ (n - k))
    {d : Nat} (a b : Fin d → Real) (C : Real) (m : Nat)
    (he : ∀ r, r ≤ m → (∑ i : Fin d, a i ^ r) = ∑ i : Fin d, b i ^ r) :
    (∑ i : Fin d, (a i + C) ^ m) = ∑ i : Fin d, (b i + C) ^ m := by
  simp_rw [binomial]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  have h := he r (by have := Finset.mem_range.mp hr; omega)
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, h]

theorem prefix_variations_translate {d : Nat} (a b : Fin d → Real) (C : Real) :
    (List.ofFn (fun j : Fin (d + 1) =>
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), (a i + C)) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), (b i + C)))).signVariations =
    (List.ofFn (fun j : Fin (d + 1) =>
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), a i) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), b i))).signVariations := by
  apply congrArg List.signVariations
  apply congrArg List.ofFn
  funext j
  simp only [Finset.sum_add_distrib]
  ring

theorem integral_eval_mul_eq_zero (H : Real → Real) (hH : Continuous H)
    (q : Polynomial Real) (s : Nat) (hq : q.natDegree ≤ s) (M : Real)
    (hz : ∀ r, r ≤ s → (∫ t in (0 : Real)..M, t ^ r * H t) = 0) :
    (∫ t in (0 : Real)..M, q.eval t * H t) = 0 := by
  have heq : (fun t : Real => q.eval t * H t) =
      (fun t : Real => ∑ r ∈ Finset.range (q.natDegree + 1), q.coeff r * (t ^ r * H t)) := by
    funext t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [heq, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro r hr
    rw [intervalIntegral.integral_const_mul, hz r (by have := Finset.mem_range.mp hr; omega), mul_zero]
  · intro r _
    exact (by fun_prop : Continuous (fun t : Real => q.coeff r * (t ^ r * H t))).intervalIntegrable 0 M


end KempMoment

-- Connection check parameterized by the exact reviewed native suppliers.
-- This is not an unconditional proof or native credit until those suppliers compile.
theorem checked_moment_connection
    (RealBinomialTheorem : (
∀ (x y : Real) (n : Nat), (x + y) ^ n = Finset.sum (Finset.range (n + 1)) (fun k : Nat => (Nat.choose n k : Real) * x ^ k * y ^ (n - k))
))
    (HingeMomentIntegralIdentity : (
(∀ (M x : Real) (r : Nat),
  (0 : Real) ≤ x → x ≤ M →
  intervalIntegral (fun t : Real => t ^ r * Max.max (x - t) (0 : Real))
      (0 : Real) M MeasureTheory.volume =
    x ^ (r + 2) / ((((r + 1 : Nat) : Real)) * (((r + 2 : Nat) : Real)))) ∧
(∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b → a ≠ b →
  Finset.sum (Finset.univ : Finset (Fin d)) a =
    Finset.sum (Finset.univ : Finset (Fin d)) b →
  let P : (Fin d → Real) → Nat → Real := fun v m =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i : Fin d => v i ^ m)
  let s : Nat := List.signVariations
    (List.ofFn (fun j : Fin (d + 1) =>
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) a -
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) b))
  let H : Real → Real := fun t =>
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (a i - t) (0 : Real)) -
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (b i - t) (0 : Real))
  ∀ (M : Real),
    (∀ i : Fin d, (0 : Real) ≤ a i ∧ (0 : Real) ≤ b i) →
    (∀ i : Fin d, a i ≤ M ∧ b i ≤ M) →
    (∃ i : Fin d, a i = M ∨ b i = M) →
    (∀ m : Nat, 2 ≤ m → m ≤ s + 2 → P a m = P b m) →
    ∀ r : Nat, r ≤ s →
      intervalIntegral (fun t : Real => t ^ r * H t)
          (0 : Real) M MeasureTheory.volume =
        (P a (r + 2) - P b (r + 2)) /
          ((((r + 1 : Nat) : Real)) * (((r + 2 : Nat) : Real))) ∧
      (P a (r + 2) - P b (r + 2)) /
          ((((r + 1 : Nat) : Real)) * (((r + 2 : Nat) : Real))) = (0 : Real))
))
    (SeparatingPolynomialForHingeDifference : (
∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b → a ≠ b →
  Finset.sum (Finset.univ : Finset (Fin d)) a =
    Finset.sum (Finset.univ : Finset (Fin d)) b →
  let P : (Fin d → Real) → Nat → Real := fun v m =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i : Fin d => v i ^ m)
  let s : Nat := List.signVariations
    (List.ofFn (fun j : Fin (d + 1) =>
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) a -
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) b))
  let H : Real → Real := fun t =>
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (a i - t) (0 : Real)) -
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (b i - t) (0 : Real))
  ∀ (M : Real),
    (∀ i : Fin d, (0 : Real) ≤ a i ∧ (0 : Real) ≤ b i) →
    (∀ i : Fin d, a i ≤ M ∧ b i ≤ M) →
    (∃ i : Fin d, a i = M ∨ b i = M) →
    (∀ m : Nat, 2 ≤ m → m ≤ s + 2 → P a m = P b m) →
    ∃ (c : Nat) (z : Fin c → Real) (ε : Real) (q : Polynomial Real),
      c ≤ s ∧
      StrictMono z ∧
      (∀ i : Fin c, H (z i) = (0 : Real)) ∧
      (ε = (1 : Real) ∨ ε = (-1 : Real)) ∧
      q = Polynomial.C ε *
        Finset.prod (Finset.univ : Finset (Fin c))
          (fun i : Fin c => (Polynomial.X : Polynomial Real) - Polynomial.C (z i)) ∧
      Polynomial.natDegree q = c ∧
      (∀ t : Real, (0 : Real) ≤ Polynomial.eval t q * H t) ∧
      (∀ t : Real, H t ≠ (0 : Real) →
        (0 : Real) < Polynomial.eval t q * H t) ∧
      (0 : Real) < intervalIntegral
        (fun t : Real => Polynomial.eval t q * H t)
        (0 : Real) M MeasureTheory.volume
)) :
(∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b → a ≠ b →
  Finset.sum (Finset.univ : Finset (Fin d)) a =
    Finset.sum (Finset.univ : Finset (Fin d)) b →
  let A : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) a
  let B : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) b
  let P : (Fin d → Real) → Nat → Real := fun v m =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i : Fin d => v i ^ m)
  let s : Nat :=
    List.signVariations (List.ofFn (fun j : Fin (d + 1) => A j - B j))
  ∃ m : Nat, 2 ≤ m ∧ m ≤ s + 2 ∧ P a m ≠ P b m) := by
  classical
  intro d a b ha hb hab hsum A B P s
  by_contra h
  have hmom (m : Nat) (hm2 : 2 ≤ m) (hms : m ≤ s + 2) : P a m = P b m := by
    by_contra hm
    exact h ⟨m, hm2, hms, hm⟩
  have hd : d ≠ 0 := by
    rintro rfl
    exact hab (Subsingleton.elim a b)
  letI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  let C : Real := (∑ i : Fin d, |a i|) + ∑ i : Fin d, |b i|
  let a' : Fin d → Real := fun i => a i + C
  let b' : Fin d → Real := fun i => b i + C
  have hsa : 0 ≤ ∑ i : Fin d, |a i| := Finset.sum_nonneg (fun i _ => abs_nonneg (a i))
  have hsb : 0 ≤ ∑ i : Fin d, |b i| := Finset.sum_nonneg (fun i _ => abs_nonneg (b i))
  have hnn (i : Fin d) : 0 ≤ a' i ∧ 0 ≤ b' i := by
    have hai : |a i| ≤ ∑ j : Fin d, |a j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
    have hbi : |b i| ≤ ∑ j : Fin d, |b j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)
    have hal := neg_abs_le (a i)
    have hbl := neg_abs_le (b i)
    dsimp [a', b', C]
    constructor <;> linarith
  have ha' : Antitone a' := by
    intro i j hij
    dsimp [a']
    linarith [ha hij]
  have hb' : Antitone b' := by
    intro i j hij
    dsimp [b']
    linarith [hb hij]
  have hab' : a' ≠ b' := by
    intro heq
    apply hab
    funext i
    have hi := congrFun heq i
    dsimp [a', b'] at hi
    linarith
  have hsum' : (∑ i : Fin d, a' i) = ∑ i : Fin d, b' i := by
    simp only [a', b', Finset.sum_add_distrib, hsum]
  let s' : Nat := (List.ofFn (fun j : Fin (d + 1) =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), a' i) -
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), b' i))).signVariations
  have hsc : s' = s := KempMoment.prefix_variations_translate a b C
  have hmom' (m : Nat) (hm2 : 2 ≤ m) (hms : m ≤ s' + 2) :
      (∑ i : Fin d, a' i ^ m) = ∑ i : Fin d, b' i ^ m := by
    apply KempMoment.power_sums_translate RealBinomialTheorem a b C m
    intro r hr
    by_cases hr0 : r = 0
    · simp [hr0]
    by_cases hr1 : r = 1
    · simpa only [hr1, pow_one] using hsum
    · exact hmom r (by omega) (by omega)
  let M : Real := Finset.sup' (Finset.univ : Finset (Fin d)) Finset.univ_nonempty
    (fun i : Fin d => max (a' i) (b' i))
  have hle (i : Fin d) : a' i ≤ M ∧ b' i ≤ M := by
    have hmax : max (a' i) (b' i) ≤ M :=
      Finset.le_sup' (fun j : Fin d => max (a' j) (b' j)) (Finset.mem_univ i)
    exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩
  have hmax : ∃ i : Fin d, a' i = M ∨ b' i = M := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin d => max (a' i) (b' i))
    by_cases habi : a' i ≤ b' i
    · exact ⟨i, Or.inr (by simpa only [max_eq_right habi] using hi.symm)⟩
    · exact ⟨i, Or.inl (by simpa only [max_eq_left (le_of_not_ge habi)] using hi.symm)⟩
  obtain ⟨c, z, eps, q, hc, hz, hroot, heps, hq, hdeg, hqnn, hqpos, hintpos⟩ :=
    SeparatingPolynomialForHingeDifference d a' b' ha' hb' hab' hsum' M hnn hle hmax hmom'
  let H' (t : Real) := (∑ i : Fin d, max (a' i - t) 0) -
    ∑ i : Fin d, max (b' i - t) 0
  have hcont : Continuous H' := by
    dsimp [H']
    fun_prop
  have hzero (r : Nat) (hr : r ≤ s') :
      (intervalIntegral (fun t : Real => t ^ r * H' t) 0 M MeasureTheory.volume) = 0 := by
    have hz := HingeMomentIntegralIdentity.2 d a' b' ha' hb' hab' hsum' M hnn hle hmax hmom' r hr
    exact hz.1.trans hz.2
  have hzeroq := KempMoment.integral_eval_mul_eq_zero H' hcont q s'
    (hdeg.le.trans hc) M hzero
  exact (ne_of_gt hintpos) hzeroq

#print axioms checked_moment_connection
