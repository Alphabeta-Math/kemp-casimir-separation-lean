import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

namespace KempRecovery

private theorem prefix_card {d : Nat} (j : Fin (d + 1)) :
    (Finset.univ.filter (fun i : Fin d => i.val < j.val)).card = j.val := by
  classical
  by_cases h : j.val < d
  · let k : Fin d := ⟨j.val, h⟩
    have he : Finset.univ.filter (fun i : Fin d => i.val < j.val) = Finset.Iio k := by
      ext i
      simp [Fin.lt_def, k]
    rw [he, Fin.card_Iio]
  · have hj : j.val = d := by omega
    have he : Finset.univ.filter (fun i : Fin d => i.val < j.val) = Finset.univ := by
      ext i
      simp [hj]
    rw [he]
    simp [hj]

theorem prefix_le_hinge {d : Nat} (a : Fin d → Real) (j : Fin (d + 1)) (t : Real) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), a i) -
      (j.val : Real) * t ≤ ∑ i : Fin d, max (a i - t) 0 := by
  classical
  have heq : (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), a i) -
      (j.val : Real) * t =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), (a i - t) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, prefix_card, nsmul_eq_mul]
  rw [heq]
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), max (a i - t) 0 :=
      Finset.sum_le_sum fun i _ => le_max_left _ _
    _ ≤ ∑ i : Fin d, max (a i - t) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => le_max_right _ _)

theorem prefix_attains_hinge {d : Nat} (a : Fin d → Real) (ha : Antitone a)
    (j : Fin (d + 1)) (hj : 0 < j.val) :
    ∃ t : Real, (∑ i : Fin d, max (a i - t) 0) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), a i) -
        (j.val : Real) * t := by
  classical
  let k : Fin d := ⟨j.val - 1, by omega⟩
  refine ⟨a k, ?_⟩
  have heq : (∑ i : Fin d, max (a i - a k) 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), (a i - a k) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < j.val
    · simp only [hi, ite_true]
      apply max_eq_left
      exact sub_nonneg.mpr (ha (show i ≤ k from by change i.val ≤ j.val - 1; omega))
    · simp only [hi, ite_false]
      apply max_eq_right
      exact sub_nonpos.mpr (ha (show k ≤ i from by change j.val - 1 ≤ i.val; omega))
  rw [heq, Finset.sum_sub_distrib, Finset.sum_const, prefix_card, nsmul_eq_mul]

theorem hinge_injective {d : Nat} (a b : Fin d → Real) (ha : Antitone a) (hb : Antitone b)
    (he : ∀ t : Real, (∑ i : Fin d, max (a i - t) 0) =
      (∑ i : Fin d, max (b i - t) 0)) : a = b := by
  classical
  have hpre (j : Fin (d + 1)) :
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), a i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), b i) := by
    by_cases hj : j.val = 0
    · simp [hj]
    · have hjp : 0 < j.val := Nat.pos_of_ne_zero hj
      obtain ⟨ta, hta⟩ := prefix_attains_hinge a ha j hjp
      obtain ⟨tb, htb⟩ := prefix_attains_hinge b hb j hjp
      have hab := prefix_le_hinge a j tb
      have hba := prefix_le_hinge b j ta
      rw [he tb, htb] at hab
      rw [← he ta, hta] at hba
      linarith
  have hstep (c : Fin d → Real) (i : Fin d) :
      (∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val < i.val + 1), c k) =
      c i + ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val < i.val), c k := by
    have hf : Finset.univ.filter (fun k : Fin d => k.val < i.val + 1) =
        insert i (Finset.univ.filter (fun k : Fin d => k.val < i.val)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hk
        by_cases heq : k = i
        · exact Or.inl heq
        · exact Or.inr (by have hne : k.val ≠ i.val := fun h => heq (Fin.ext h); omega)
      · rintro (rfl | hk) <;> omega
    rw [hf, Finset.sum_insert (by simp)]
  funext i
  have h₀ := hpre i.castSucc
  have h₁ := hpre i.succ
  change (∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val < i.val), a k) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val < i.val), b k) at h₀
  change (∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val < i.val + 1), a k) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val < i.val + 1), b k) at h₁
  rw [hstep a i, hstep b i] at h₁
  linarith

theorem hinge_difference_nonzero {d : Nat} (a b : Fin d → Real)
    (ha : Antitone a) (hb : Antitone b) (hab : a ≠ b) :
    ∃ t : Real, (∑ i : Fin d, max (a i - t) 0) -
      (∑ i : Fin d, max (b i - t) 0) ≠ 0 := by
  by_contra h
  push Not at h
  exact hab (hinge_injective a b ha hb (fun t => sub_eq_zero.mp (h t)))

#print axioms hinge_injective
#print axioms hinge_difference_nonzero

end KempRecovery
