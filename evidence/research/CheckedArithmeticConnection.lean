import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Data.List.SignVariations
import Mathlib.Data.List.OfFn

namespace KempCount

abbrev Bounded (n m : Nat) := {p : Nat.Partition n // ∀ a ∈ p.parts, a ≤ m}

noncomputable instance boundedFintype (n m : Nat) : Fintype (Bounded n m) :=
  Fintype.ofFinite _

noncomputable def count (n m : Nat) : Nat := Fintype.card (Bounded n m)

noncomputable def noPartEquiv (n m : Nat) :
    {p : Bounded n (m + 1) // m + 1 ∉ p.val.parts} ≃ Bounded n m where
  toFun p := ⟨p.val.val, fun a ha => by
    have hle := p.val.property a ha
    have hne : a ≠ m + 1 := fun h => p.property (h ▸ ha)
    omega⟩
  invFun p := ⟨⟨p.val, fun a ha => (p.property a ha).trans (Nat.le_succ m)⟩, by
    intro hm
    have := p.property (m + 1) hm
    omega⟩
  left_inv p := Subtype.ext (Subtype.ext rfl)
  right_inv p := Subtype.ext rfl

noncomputable def withPartEquiv (n m : Nat) (hmn : m + 1 ≤ n) :
    {p : Bounded n (m + 1) // m + 1 ∈ p.val.parts} ≃ Bounded (n - (m + 1)) (m + 1) where
  toFun p := ⟨Nat.Partition.partitionWithPartEquiv (Nat.succ_pos m) hmn ⟨p.val.val, p.property⟩,
    fun a ha => p.val.property a (Multiset.erase_subset _ _ ha)⟩
  invFun q := ⟨⟨(Nat.Partition.partitionWithPartEquiv (Nat.succ_pos m) hmn).symm q.val, by
      intro a ha
      rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts] at ha
      rcases Multiset.mem_cons.mp ha with h | h
      · exact h.le
      · exact q.property a h⟩, by
    simp only [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.mem_cons, true_or]⟩
  left_inv p := by
    have he := congrArg
      (fun q : {r : Nat.Partition n // m + 1 ∈ r.parts} => q.val)
      ((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos m) hmn).symm_apply_apply
        ⟨p.val.val, p.property⟩)
    exact Subtype.ext (Subtype.ext he)
  right_inv q := by
    apply Subtype.ext
    exact (Nat.Partition.partitionWithPartEquiv (Nat.succ_pos m) hmn).apply_symm_apply q.val

theorem count_rec (n m : Nat) (hmn : m + 1 ≤ n) :
    count n (m + 1) = count n m + count (n - (m + 1)) (m + 1) := by
  classical
  have hs := Fintype.card_congr (Equiv.sumCompl
    (fun p : Bounded n (m + 1) => m + 1 ∈ p.val.parts))
  rw [Fintype.card_sum, Fintype.card_congr (withPartEquiv n m hmn),
    Fintype.card_congr (noPartEquiv n m)] at hs
  exact hs.symm.trans (Nat.add_comm _ _)

noncomputable def largerEquiv (n m : Nat) (hn : n < m + 1) :
    Bounded n (m + 1) ≃ Bounded n m :=
  Equiv.subtypeEquivRight fun p => ⟨fun _ a ha =>
    (p.le_of_mem_parts ha).trans (by omega), fun h a ha => (h a ha).trans (Nat.le_succ m)⟩

theorem count_large (n m : Nat) (hn : n < m + 1) : count n (m + 1) = count n m :=
  Fintype.card_congr (largerEquiv n m hn)

theorem count_zero (m : Nat) : count 0 m = 1 := by
  letI : Unique (Bounded 0 m) :=
    { default := ⟨default, by simp⟩
      uniq := fun _ => Subsingleton.elim _ _ }
  exact Fintype.card_unique

theorem count_bound_zero (n : Nat) (hn : 0 < n) : count n 0 = 0 := by
  letI : IsEmpty (Bounded n 0) := ⟨fun p => by
    have hp : p.val.parts = 0 := Multiset.eq_zero_of_forall_notMem fun a ha => by
      have hpos := p.val.parts_pos ha
      have hle := p.property a ha
      omega
    have hs := p.val.parts_sum
    rw [hp, Multiset.sum_zero] at hs
    omega⟩
  exact Fintype.card_eq_zero

noncomputable def allEquiv (n : Nat) : Bounded n n ≃ Nat.Partition n where
  toFun := Subtype.val
  invFun p := ⟨p, fun a ha => p.le_of_mem_parts ha⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

theorem card_eq_count (n : Nat) : Fintype.card (Nat.Partition n) = count n n :=
  (Fintype.card_congr (allEquiv n)).symm

def pc (n m : Nat) : Nat :=
  if hn : n = 0 then 1 else
  if hm : m = 0 then 0 else
  if m ≤ n then pc n (m - 1) + pc (n - m) m else pc n (m - 1)
termination_by n + m
decreasing_by all_goals omega

theorem count_eq_pc (n m : Nat) : count n m = pc n m := by
  have aux : ∀ t n m : Nat, n + m = t → count n m = pc n m := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro n m hnm
      rw [pc]
      split_ifs with hn hm hmn
      · subst n
        exact count_zero m
      · subst m
        exact count_bound_zero n (Nat.pos_of_ne_zero hn)
      · have he : m - 1 + 1 = m := by omega
        have hr : count n m = count n (m - 1) + count (n - m) m := by
          simpa only [he] using count_rec n (m - 1) (by omega)
        rw [hr, ih (n + (m - 1)) (by omega) n (m - 1) rfl,
          ih ((n - m) + m) (by omega) (n - m) m rfl]
      · have he : m - 1 + 1 = m := by omega
        have hr : count n m = count n (m - 1) := by
          simpa only [he] using count_large n (m - 1) (by omega)
        rw [hr, ih (n + (m - 1)) (by omega) n (m - 1) rfl]
  exact aux (n + m) n m rfl

theorem card_eq_pc (n : Nat) : Fintype.card (Nat.Partition n) = pc n n :=
  (card_eq_count n).trans (count_eq_pc n n)


end KempCount

namespace KempCount

theorem count_above (n m : Nat) (h : n ≤ m) : count n m = count n n := by
  classical
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun p : Nat.Partition n =>
    (show (∀ a ∈ p.parts, a ≤ m) ↔ (∀ a ∈ p.parts, a ≤ n) from
      ⟨fun _ a ha => p.le_of_mem_parts ha, fun hp a ha => (hp a ha).trans h⟩)))

private theorem count_2_0 : count 2 0 = 0 := by exact count_bound_zero 2 (by decide)

private theorem count_1_0 : count 1 0 = 0 := by exact count_bound_zero 1 (by decide)

private theorem count_0_0 : count 0 0 = 1 := by exact count_zero 0

private theorem count_1_1 : count 1 1 = 1 := by
  have h := count_rec 1 0 (by decide)
  rw [count_1_0, ((count_above 0 1 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_2_1 : count 2 1 = 1 := by
  have h := count_rec 2 0 (by decide)
  rw [count_2_0, count_1_1] at h
  exact h

private theorem count_2_2 : count 2 2 = 2 := by
  have h := count_rec 2 1 (by decide)
  rw [count_2_1, ((count_above 0 2 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_3_0 : count 3 0 = 0 := by exact count_bound_zero 3 (by decide)

private theorem count_3_1 : count 3 1 = 1 := by
  have h := count_rec 3 0 (by decide)
  rw [count_3_0, count_2_1] at h
  exact h

private theorem count_3_2 : count 3 2 = 2 := by
  have h := count_rec 3 1 (by decide)
  rw [count_3_1, ((count_above 1 2 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_3_3 : count 3 3 = 3 := by
  have h := count_rec 3 2 (by decide)
  rw [count_3_2, ((count_above 0 3 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_4_0 : count 4 0 = 0 := by exact count_bound_zero 4 (by decide)

private theorem count_4_1 : count 4 1 = 1 := by
  have h := count_rec 4 0 (by decide)
  rw [count_4_0, count_3_1] at h
  exact h

private theorem count_4_2 : count 4 2 = 3 := by
  have h := count_rec 4 1 (by decide)
  rw [count_4_1, count_2_2] at h
  exact h

private theorem count_4_3 : count 4 3 = 4 := by
  have h := count_rec 4 2 (by decide)
  rw [count_4_2, ((count_above 1 3 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_4_4 : count 4 4 = 5 := by
  have h := count_rec 4 3 (by decide)
  rw [count_4_3, ((count_above 0 4 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_5_0 : count 5 0 = 0 := by exact count_bound_zero 5 (by decide)

private theorem count_5_1 : count 5 1 = 1 := by
  have h := count_rec 5 0 (by decide)
  rw [count_5_0, count_4_1] at h
  exact h

private theorem count_5_2 : count 5 2 = 3 := by
  have h := count_rec 5 1 (by decide)
  rw [count_5_1, count_3_2] at h
  exact h

private theorem count_5_3 : count 5 3 = 5 := by
  have h := count_rec 5 2 (by decide)
  rw [count_5_2, ((count_above 2 3 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_5_4 : count 5 4 = 6 := by
  have h := count_rec 5 3 (by decide)
  rw [count_5_3, ((count_above 1 4 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_5_5 : count 5 5 = 7 := by
  have h := count_rec 5 4 (by decide)
  rw [count_5_4, ((count_above 0 5 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_6_0 : count 6 0 = 0 := by exact count_bound_zero 6 (by decide)

private theorem count_6_1 : count 6 1 = 1 := by
  have h := count_rec 6 0 (by decide)
  rw [count_6_0, count_5_1] at h
  exact h

private theorem count_6_2 : count 6 2 = 4 := by
  have h := count_rec 6 1 (by decide)
  rw [count_6_1, count_4_2] at h
  exact h

private theorem count_6_3 : count 6 3 = 7 := by
  have h := count_rec 6 2 (by decide)
  rw [count_6_2, count_3_3] at h
  exact h

private theorem count_6_4 : count 6 4 = 9 := by
  have h := count_rec 6 3 (by decide)
  rw [count_6_3, ((count_above 2 4 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_6_5 : count 6 5 = 10 := by
  have h := count_rec 6 4 (by decide)
  rw [count_6_4, ((count_above 1 5 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_6_6 : count 6 6 = 11 := by
  have h := count_rec 6 5 (by decide)
  rw [count_6_5, ((count_above 0 6 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_7_0 : count 7 0 = 0 := by exact count_bound_zero 7 (by decide)

private theorem count_7_1 : count 7 1 = 1 := by
  have h := count_rec 7 0 (by decide)
  rw [count_7_0, count_6_1] at h
  exact h

private theorem count_7_2 : count 7 2 = 4 := by
  have h := count_rec 7 1 (by decide)
  rw [count_7_1, count_5_2] at h
  exact h

private theorem count_7_3 : count 7 3 = 8 := by
  have h := count_rec 7 2 (by decide)
  rw [count_7_2, count_4_3] at h
  exact h

private theorem count_7_4 : count 7 4 = 11 := by
  have h := count_rec 7 3 (by decide)
  rw [count_7_3, ((count_above 3 4 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_7_5 : count 7 5 = 13 := by
  have h := count_rec 7 4 (by decide)
  rw [count_7_4, ((count_above 2 5 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_7_6 : count 7 6 = 14 := by
  have h := count_rec 7 5 (by decide)
  rw [count_7_5, ((count_above 1 6 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_7_7 : count 7 7 = 15 := by
  have h := count_rec 7 6 (by decide)
  rw [count_7_6, ((count_above 0 7 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_8_0 : count 8 0 = 0 := by exact count_bound_zero 8 (by decide)

private theorem count_8_1 : count 8 1 = 1 := by
  have h := count_rec 8 0 (by decide)
  rw [count_8_0, count_7_1] at h
  exact h

private theorem count_8_2 : count 8 2 = 5 := by
  have h := count_rec 8 1 (by decide)
  rw [count_8_1, count_6_2] at h
  exact h

private theorem count_8_3 : count 8 3 = 10 := by
  have h := count_rec 8 2 (by decide)
  rw [count_8_2, count_5_3] at h
  exact h

private theorem count_8_4 : count 8 4 = 15 := by
  have h := count_rec 8 3 (by decide)
  rw [count_8_3, count_4_4] at h
  exact h

private theorem count_8_5 : count 8 5 = 18 := by
  have h := count_rec 8 4 (by decide)
  rw [count_8_4, ((count_above 3 5 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_8_6 : count 8 6 = 20 := by
  have h := count_rec 8 5 (by decide)
  rw [count_8_5, ((count_above 2 6 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_8_7 : count 8 7 = 21 := by
  have h := count_rec 8 6 (by decide)
  rw [count_8_6, ((count_above 1 7 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_8_8 : count 8 8 = 22 := by
  have h := count_rec 8 7 (by decide)
  rw [count_8_7, ((count_above 0 8 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_9_0 : count 9 0 = 0 := by exact count_bound_zero 9 (by decide)

private theorem count_9_1 : count 9 1 = 1 := by
  have h := count_rec 9 0 (by decide)
  rw [count_9_0, count_8_1] at h
  exact h

private theorem count_9_2 : count 9 2 = 5 := by
  have h := count_rec 9 1 (by decide)
  rw [count_9_1, count_7_2] at h
  exact h

private theorem count_9_3 : count 9 3 = 12 := by
  have h := count_rec 9 2 (by decide)
  rw [count_9_2, count_6_3] at h
  exact h

private theorem count_9_4 : count 9 4 = 18 := by
  have h := count_rec 9 3 (by decide)
  rw [count_9_3, count_5_4] at h
  exact h

private theorem count_9_5 : count 9 5 = 23 := by
  have h := count_rec 9 4 (by decide)
  rw [count_9_4, ((count_above 4 5 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_9_6 : count 9 6 = 26 := by
  have h := count_rec 9 5 (by decide)
  rw [count_9_5, ((count_above 3 6 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_9_7 : count 9 7 = 28 := by
  have h := count_rec 9 6 (by decide)
  rw [count_9_6, ((count_above 2 7 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_9_8 : count 9 8 = 29 := by
  have h := count_rec 9 7 (by decide)
  rw [count_9_7, ((count_above 1 8 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_9_9 : count 9 9 = 30 := by
  have h := count_rec 9 8 (by decide)
  rw [count_9_8, ((count_above 0 9 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_10_0 : count 10 0 = 0 := by exact count_bound_zero 10 (by decide)

private theorem count_10_1 : count 10 1 = 1 := by
  have h := count_rec 10 0 (by decide)
  rw [count_10_0, count_9_1] at h
  exact h

private theorem count_10_2 : count 10 2 = 6 := by
  have h := count_rec 10 1 (by decide)
  rw [count_10_1, count_8_2] at h
  exact h

private theorem count_10_3 : count 10 3 = 14 := by
  have h := count_rec 10 2 (by decide)
  rw [count_10_2, count_7_3] at h
  exact h

private theorem count_10_4 : count 10 4 = 23 := by
  have h := count_rec 10 3 (by decide)
  rw [count_10_3, count_6_4] at h
  exact h

private theorem count_10_5 : count 10 5 = 30 := by
  have h := count_rec 10 4 (by decide)
  rw [count_10_4, count_5_5] at h
  exact h

private theorem count_10_6 : count 10 6 = 35 := by
  have h := count_rec 10 5 (by decide)
  rw [count_10_5, ((count_above 4 6 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_10_7 : count 10 7 = 38 := by
  have h := count_rec 10 6 (by decide)
  rw [count_10_6, ((count_above 3 7 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_10_8 : count 10 8 = 40 := by
  have h := count_rec 10 7 (by decide)
  rw [count_10_7, ((count_above 2 8 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_10_9 : count 10 9 = 41 := by
  have h := count_rec 10 8 (by decide)
  rw [count_10_8, ((count_above 1 9 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_10_10 : count 10 10 = 42 := by
  have h := count_rec 10 9 (by decide)
  rw [count_10_9, ((count_above 0 10 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_11_0 : count 11 0 = 0 := by exact count_bound_zero 11 (by decide)

private theorem count_11_1 : count 11 1 = 1 := by
  have h := count_rec 11 0 (by decide)
  rw [count_11_0, count_10_1] at h
  exact h

private theorem count_11_2 : count 11 2 = 6 := by
  have h := count_rec 11 1 (by decide)
  rw [count_11_1, count_9_2] at h
  exact h

private theorem count_11_3 : count 11 3 = 16 := by
  have h := count_rec 11 2 (by decide)
  rw [count_11_2, count_8_3] at h
  exact h

private theorem count_11_4 : count 11 4 = 27 := by
  have h := count_rec 11 3 (by decide)
  rw [count_11_3, count_7_4] at h
  exact h

private theorem count_11_5 : count 11 5 = 37 := by
  have h := count_rec 11 4 (by decide)
  rw [count_11_4, count_6_5] at h
  exact h

private theorem count_11_6 : count 11 6 = 44 := by
  have h := count_rec 11 5 (by decide)
  rw [count_11_5, ((count_above 5 6 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_11_7 : count 11 7 = 49 := by
  have h := count_rec 11 6 (by decide)
  rw [count_11_6, ((count_above 4 7 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_11_8 : count 11 8 = 52 := by
  have h := count_rec 11 7 (by decide)
  rw [count_11_7, ((count_above 3 8 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_11_9 : count 11 9 = 54 := by
  have h := count_rec 11 8 (by decide)
  rw [count_11_8, ((count_above 2 9 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_11_10 : count 11 10 = 55 := by
  have h := count_rec 11 9 (by decide)
  rw [count_11_9, ((count_above 1 10 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_11_11 : count 11 11 = 56 := by
  have h := count_rec 11 10 (by decide)
  rw [count_11_10, ((count_above 0 11 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_12_0 : count 12 0 = 0 := by exact count_bound_zero 12 (by decide)

private theorem count_12_1 : count 12 1 = 1 := by
  have h := count_rec 12 0 (by decide)
  rw [count_12_0, count_11_1] at h
  exact h

private theorem count_12_2 : count 12 2 = 7 := by
  have h := count_rec 12 1 (by decide)
  rw [count_12_1, count_10_2] at h
  exact h

private theorem count_12_3 : count 12 3 = 19 := by
  have h := count_rec 12 2 (by decide)
  rw [count_12_2, count_9_3] at h
  exact h

private theorem count_12_4 : count 12 4 = 34 := by
  have h := count_rec 12 3 (by decide)
  rw [count_12_3, count_8_4] at h
  exact h

private theorem count_12_5 : count 12 5 = 47 := by
  have h := count_rec 12 4 (by decide)
  rw [count_12_4, count_7_5] at h
  exact h

private theorem count_12_6 : count 12 6 = 58 := by
  have h := count_rec 12 5 (by decide)
  rw [count_12_5, count_6_6] at h
  exact h

private theorem count_12_7 : count 12 7 = 65 := by
  have h := count_rec 12 6 (by decide)
  rw [count_12_6, ((count_above 5 7 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_12_8 : count 12 8 = 70 := by
  have h := count_rec 12 7 (by decide)
  rw [count_12_7, ((count_above 4 8 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_12_9 : count 12 9 = 73 := by
  have h := count_rec 12 8 (by decide)
  rw [count_12_8, ((count_above 3 9 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_12_10 : count 12 10 = 75 := by
  have h := count_rec 12 9 (by decide)
  rw [count_12_9, ((count_above 2 10 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_12_11 : count 12 11 = 76 := by
  have h := count_rec 12 10 (by decide)
  rw [count_12_10, ((count_above 1 11 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_12_12 : count 12 12 = 77 := by
  have h := count_rec 12 11 (by decide)
  rw [count_12_11, ((count_above 0 12 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_13_0 : count 13 0 = 0 := by exact count_bound_zero 13 (by decide)

private theorem count_13_1 : count 13 1 = 1 := by
  have h := count_rec 13 0 (by decide)
  rw [count_13_0, count_12_1] at h
  exact h

private theorem count_13_2 : count 13 2 = 7 := by
  have h := count_rec 13 1 (by decide)
  rw [count_13_1, count_11_2] at h
  exact h

private theorem count_13_3 : count 13 3 = 21 := by
  have h := count_rec 13 2 (by decide)
  rw [count_13_2, count_10_3] at h
  exact h

private theorem count_13_4 : count 13 4 = 39 := by
  have h := count_rec 13 3 (by decide)
  rw [count_13_3, count_9_4] at h
  exact h

private theorem count_13_5 : count 13 5 = 57 := by
  have h := count_rec 13 4 (by decide)
  rw [count_13_4, count_8_5] at h
  exact h

private theorem count_13_6 : count 13 6 = 71 := by
  have h := count_rec 13 5 (by decide)
  rw [count_13_5, count_7_6] at h
  exact h

private theorem count_13_7 : count 13 7 = 82 := by
  have h := count_rec 13 6 (by decide)
  rw [count_13_6, ((count_above 6 7 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_13_8 : count 13 8 = 89 := by
  have h := count_rec 13 7 (by decide)
  rw [count_13_7, ((count_above 5 8 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_13_9 : count 13 9 = 94 := by
  have h := count_rec 13 8 (by decide)
  rw [count_13_8, ((count_above 4 9 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_13_10 : count 13 10 = 97 := by
  have h := count_rec 13 9 (by decide)
  rw [count_13_9, ((count_above 3 10 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_13_11 : count 13 11 = 99 := by
  have h := count_rec 13 10 (by decide)
  rw [count_13_10, ((count_above 2 11 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_13_12 : count 13 12 = 100 := by
  have h := count_rec 13 11 (by decide)
  rw [count_13_11, ((count_above 1 12 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_13_13 : count 13 13 = 101 := by
  have h := count_rec 13 12 (by decide)
  rw [count_13_12, ((count_above 0 13 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_14_0 : count 14 0 = 0 := by exact count_bound_zero 14 (by decide)

private theorem count_14_1 : count 14 1 = 1 := by
  have h := count_rec 14 0 (by decide)
  rw [count_14_0, count_13_1] at h
  exact h

private theorem count_14_2 : count 14 2 = 8 := by
  have h := count_rec 14 1 (by decide)
  rw [count_14_1, count_12_2] at h
  exact h

private theorem count_14_3 : count 14 3 = 24 := by
  have h := count_rec 14 2 (by decide)
  rw [count_14_2, count_11_3] at h
  exact h

private theorem count_14_4 : count 14 4 = 47 := by
  have h := count_rec 14 3 (by decide)
  rw [count_14_3, count_10_4] at h
  exact h

private theorem count_14_5 : count 14 5 = 70 := by
  have h := count_rec 14 4 (by decide)
  rw [count_14_4, count_9_5] at h
  exact h

private theorem count_14_6 : count 14 6 = 90 := by
  have h := count_rec 14 5 (by decide)
  rw [count_14_5, count_8_6] at h
  exact h

private theorem count_14_7 : count 14 7 = 105 := by
  have h := count_rec 14 6 (by decide)
  rw [count_14_6, count_7_7] at h
  exact h

private theorem count_14_8 : count 14 8 = 116 := by
  have h := count_rec 14 7 (by decide)
  rw [count_14_7, ((count_above 6 8 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_14_9 : count 14 9 = 123 := by
  have h := count_rec 14 8 (by decide)
  rw [count_14_8, ((count_above 5 9 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_14_10 : count 14 10 = 128 := by
  have h := count_rec 14 9 (by decide)
  rw [count_14_9, ((count_above 4 10 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_14_11 : count 14 11 = 131 := by
  have h := count_rec 14 10 (by decide)
  rw [count_14_10, ((count_above 3 11 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_14_12 : count 14 12 = 133 := by
  have h := count_rec 14 11 (by decide)
  rw [count_14_11, ((count_above 2 12 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_14_13 : count 14 13 = 134 := by
  have h := count_rec 14 12 (by decide)
  rw [count_14_12, ((count_above 1 13 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_14_14 : count 14 14 = 135 := by
  have h := count_rec 14 13 (by decide)
  rw [count_14_13, ((count_above 0 14 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_15_0 : count 15 0 = 0 := by exact count_bound_zero 15 (by decide)

private theorem count_15_1 : count 15 1 = 1 := by
  have h := count_rec 15 0 (by decide)
  rw [count_15_0, count_14_1] at h
  exact h

private theorem count_15_2 : count 15 2 = 8 := by
  have h := count_rec 15 1 (by decide)
  rw [count_15_1, count_13_2] at h
  exact h

private theorem count_15_3 : count 15 3 = 27 := by
  have h := count_rec 15 2 (by decide)
  rw [count_15_2, count_12_3] at h
  exact h

private theorem count_15_4 : count 15 4 = 54 := by
  have h := count_rec 15 3 (by decide)
  rw [count_15_3, count_11_4] at h
  exact h

private theorem count_15_5 : count 15 5 = 84 := by
  have h := count_rec 15 4 (by decide)
  rw [count_15_4, count_10_5] at h
  exact h

private theorem count_15_6 : count 15 6 = 110 := by
  have h := count_rec 15 5 (by decide)
  rw [count_15_5, count_9_6] at h
  exact h

private theorem count_15_7 : count 15 7 = 131 := by
  have h := count_rec 15 6 (by decide)
  rw [count_15_6, count_8_7] at h
  exact h

private theorem count_15_8 : count 15 8 = 146 := by
  have h := count_rec 15 7 (by decide)
  rw [count_15_7, ((count_above 7 8 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_15_9 : count 15 9 = 157 := by
  have h := count_rec 15 8 (by decide)
  rw [count_15_8, ((count_above 6 9 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_15_10 : count 15 10 = 164 := by
  have h := count_rec 15 9 (by decide)
  rw [count_15_9, ((count_above 5 10 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_15_11 : count 15 11 = 169 := by
  have h := count_rec 15 10 (by decide)
  rw [count_15_10, ((count_above 4 11 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_15_12 : count 15 12 = 172 := by
  have h := count_rec 15 11 (by decide)
  rw [count_15_11, ((count_above 3 12 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_15_13 : count 15 13 = 174 := by
  have h := count_rec 15 12 (by decide)
  rw [count_15_12, ((count_above 2 13 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_15_14 : count 15 14 = 175 := by
  have h := count_rec 15 13 (by decide)
  rw [count_15_13, ((count_above 1 14 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_15_15 : count 15 15 = 176 := by
  have h := count_rec 15 14 (by decide)
  rw [count_15_14, ((count_above 0 15 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_16_0 : count 16 0 = 0 := by exact count_bound_zero 16 (by decide)

private theorem count_16_1 : count 16 1 = 1 := by
  have h := count_rec 16 0 (by decide)
  rw [count_16_0, count_15_1] at h
  exact h

private theorem count_16_2 : count 16 2 = 9 := by
  have h := count_rec 16 1 (by decide)
  rw [count_16_1, count_14_2] at h
  exact h

private theorem count_16_3 : count 16 3 = 30 := by
  have h := count_rec 16 2 (by decide)
  rw [count_16_2, count_13_3] at h
  exact h

private theorem count_16_4 : count 16 4 = 64 := by
  have h := count_rec 16 3 (by decide)
  rw [count_16_3, count_12_4] at h
  exact h

private theorem count_16_5 : count 16 5 = 101 := by
  have h := count_rec 16 4 (by decide)
  rw [count_16_4, count_11_5] at h
  exact h

private theorem count_16_6 : count 16 6 = 136 := by
  have h := count_rec 16 5 (by decide)
  rw [count_16_5, count_10_6] at h
  exact h

private theorem count_16_7 : count 16 7 = 164 := by
  have h := count_rec 16 6 (by decide)
  rw [count_16_6, count_9_7] at h
  exact h

private theorem count_16_8 : count 16 8 = 186 := by
  have h := count_rec 16 7 (by decide)
  rw [count_16_7, count_8_8] at h
  exact h

private theorem count_16_9 : count 16 9 = 201 := by
  have h := count_rec 16 8 (by decide)
  rw [count_16_8, ((count_above 7 9 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_16_10 : count 16 10 = 212 := by
  have h := count_rec 16 9 (by decide)
  rw [count_16_9, ((count_above 6 10 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_16_11 : count 16 11 = 219 := by
  have h := count_rec 16 10 (by decide)
  rw [count_16_10, ((count_above 5 11 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_16_12 : count 16 12 = 224 := by
  have h := count_rec 16 11 (by decide)
  rw [count_16_11, ((count_above 4 12 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_16_13 : count 16 13 = 227 := by
  have h := count_rec 16 12 (by decide)
  rw [count_16_12, ((count_above 3 13 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_16_14 : count 16 14 = 229 := by
  have h := count_rec 16 13 (by decide)
  rw [count_16_13, ((count_above 2 14 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_16_15 : count 16 15 = 230 := by
  have h := count_rec 16 14 (by decide)
  rw [count_16_14, ((count_above 1 15 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_16_16 : count 16 16 = 231 := by
  have h := count_rec 16 15 (by decide)
  rw [count_16_15, ((count_above 0 16 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_17_0 : count 17 0 = 0 := by exact count_bound_zero 17 (by decide)

private theorem count_17_1 : count 17 1 = 1 := by
  have h := count_rec 17 0 (by decide)
  rw [count_17_0, count_16_1] at h
  exact h

private theorem count_17_2 : count 17 2 = 9 := by
  have h := count_rec 17 1 (by decide)
  rw [count_17_1, count_15_2] at h
  exact h

private theorem count_17_3 : count 17 3 = 33 := by
  have h := count_rec 17 2 (by decide)
  rw [count_17_2, count_14_3] at h
  exact h

private theorem count_17_4 : count 17 4 = 72 := by
  have h := count_rec 17 3 (by decide)
  rw [count_17_3, count_13_4] at h
  exact h

private theorem count_17_5 : count 17 5 = 119 := by
  have h := count_rec 17 4 (by decide)
  rw [count_17_4, count_12_5] at h
  exact h

private theorem count_17_6 : count 17 6 = 163 := by
  have h := count_rec 17 5 (by decide)
  rw [count_17_5, count_11_6] at h
  exact h

private theorem count_17_7 : count 17 7 = 201 := by
  have h := count_rec 17 6 (by decide)
  rw [count_17_6, count_10_7] at h
  exact h

private theorem count_17_8 : count 17 8 = 230 := by
  have h := count_rec 17 7 (by decide)
  rw [count_17_7, count_9_8] at h
  exact h

private theorem count_17_9 : count 17 9 = 252 := by
  have h := count_rec 17 8 (by decide)
  rw [count_17_8, ((count_above 8 9 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_17_10 : count 17 10 = 267 := by
  have h := count_rec 17 9 (by decide)
  rw [count_17_9, ((count_above 7 10 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_17_11 : count 17 11 = 278 := by
  have h := count_rec 17 10 (by decide)
  rw [count_17_10, ((count_above 6 11 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_17_12 : count 17 12 = 285 := by
  have h := count_rec 17 11 (by decide)
  rw [count_17_11, ((count_above 5 12 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_17_13 : count 17 13 = 290 := by
  have h := count_rec 17 12 (by decide)
  rw [count_17_12, ((count_above 4 13 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_17_14 : count 17 14 = 293 := by
  have h := count_rec 17 13 (by decide)
  rw [count_17_13, ((count_above 3 14 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_17_15 : count 17 15 = 295 := by
  have h := count_rec 17 14 (by decide)
  rw [count_17_14, ((count_above 2 15 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_17_16 : count 17 16 = 296 := by
  have h := count_rec 17 15 (by decide)
  rw [count_17_15, ((count_above 1 16 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_17_17 : count 17 17 = 297 := by
  have h := count_rec 17 16 (by decide)
  rw [count_17_16, ((count_above 0 17 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_18_0 : count 18 0 = 0 := by exact count_bound_zero 18 (by decide)

private theorem count_18_1 : count 18 1 = 1 := by
  have h := count_rec 18 0 (by decide)
  rw [count_18_0, count_17_1] at h
  exact h

private theorem count_18_2 : count 18 2 = 10 := by
  have h := count_rec 18 1 (by decide)
  rw [count_18_1, count_16_2] at h
  exact h

private theorem count_18_3 : count 18 3 = 37 := by
  have h := count_rec 18 2 (by decide)
  rw [count_18_2, count_15_3] at h
  exact h

private theorem count_18_4 : count 18 4 = 84 := by
  have h := count_rec 18 3 (by decide)
  rw [count_18_3, count_14_4] at h
  exact h

private theorem count_18_5 : count 18 5 = 141 := by
  have h := count_rec 18 4 (by decide)
  rw [count_18_4, count_13_5] at h
  exact h

private theorem count_18_6 : count 18 6 = 199 := by
  have h := count_rec 18 5 (by decide)
  rw [count_18_5, count_12_6] at h
  exact h

private theorem count_18_7 : count 18 7 = 248 := by
  have h := count_rec 18 6 (by decide)
  rw [count_18_6, count_11_7] at h
  exact h

private theorem count_18_8 : count 18 8 = 288 := by
  have h := count_rec 18 7 (by decide)
  rw [count_18_7, count_10_8] at h
  exact h

private theorem count_18_9 : count 18 9 = 318 := by
  have h := count_rec 18 8 (by decide)
  rw [count_18_8, count_9_9] at h
  exact h

private theorem count_18_10 : count 18 10 = 340 := by
  have h := count_rec 18 9 (by decide)
  rw [count_18_9, ((count_above 8 10 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_18_11 : count 18 11 = 355 := by
  have h := count_rec 18 10 (by decide)
  rw [count_18_10, ((count_above 7 11 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_18_12 : count 18 12 = 366 := by
  have h := count_rec 18 11 (by decide)
  rw [count_18_11, ((count_above 6 12 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_18_13 : count 18 13 = 373 := by
  have h := count_rec 18 12 (by decide)
  rw [count_18_12, ((count_above 5 13 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_18_14 : count 18 14 = 378 := by
  have h := count_rec 18 13 (by decide)
  rw [count_18_13, ((count_above 4 14 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_18_15 : count 18 15 = 381 := by
  have h := count_rec 18 14 (by decide)
  rw [count_18_14, ((count_above 3 15 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_18_16 : count 18 16 = 383 := by
  have h := count_rec 18 15 (by decide)
  rw [count_18_15, ((count_above 2 16 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_18_17 : count 18 17 = 384 := by
  have h := count_rec 18 16 (by decide)
  rw [count_18_16, ((count_above 1 17 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_18_18 : count 18 18 = 385 := by
  have h := count_rec 18 17 (by decide)
  rw [count_18_17, ((count_above 0 18 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_19_0 : count 19 0 = 0 := by exact count_bound_zero 19 (by decide)

private theorem count_19_1 : count 19 1 = 1 := by
  have h := count_rec 19 0 (by decide)
  rw [count_19_0, count_18_1] at h
  exact h

private theorem count_19_2 : count 19 2 = 10 := by
  have h := count_rec 19 1 (by decide)
  rw [count_19_1, count_17_2] at h
  exact h

private theorem count_19_3 : count 19 3 = 40 := by
  have h := count_rec 19 2 (by decide)
  rw [count_19_2, count_16_3] at h
  exact h

private theorem count_19_4 : count 19 4 = 94 := by
  have h := count_rec 19 3 (by decide)
  rw [count_19_3, count_15_4] at h
  exact h

private theorem count_19_5 : count 19 5 = 164 := by
  have h := count_rec 19 4 (by decide)
  rw [count_19_4, count_14_5] at h
  exact h

private theorem count_19_6 : count 19 6 = 235 := by
  have h := count_rec 19 5 (by decide)
  rw [count_19_5, count_13_6] at h
  exact h

private theorem count_19_7 : count 19 7 = 300 := by
  have h := count_rec 19 6 (by decide)
  rw [count_19_6, count_12_7] at h
  exact h

private theorem count_19_8 : count 19 8 = 352 := by
  have h := count_rec 19 7 (by decide)
  rw [count_19_7, count_11_8] at h
  exact h

private theorem count_19_9 : count 19 9 = 393 := by
  have h := count_rec 19 8 (by decide)
  rw [count_19_8, count_10_9] at h
  exact h

private theorem count_19_10 : count 19 10 = 423 := by
  have h := count_rec 19 9 (by decide)
  rw [count_19_9, ((count_above 9 10 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_19_11 : count 19 11 = 445 := by
  have h := count_rec 19 10 (by decide)
  rw [count_19_10, ((count_above 8 11 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_19_12 : count 19 12 = 460 := by
  have h := count_rec 19 11 (by decide)
  rw [count_19_11, ((count_above 7 12 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_19_13 : count 19 13 = 471 := by
  have h := count_rec 19 12 (by decide)
  rw [count_19_12, ((count_above 6 13 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_19_14 : count 19 14 = 478 := by
  have h := count_rec 19 13 (by decide)
  rw [count_19_13, ((count_above 5 14 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_19_15 : count 19 15 = 483 := by
  have h := count_rec 19 14 (by decide)
  rw [count_19_14, ((count_above 4 15 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_19_16 : count 19 16 = 486 := by
  have h := count_rec 19 15 (by decide)
  rw [count_19_15, ((count_above 3 16 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_19_17 : count 19 17 = 488 := by
  have h := count_rec 19 16 (by decide)
  rw [count_19_16, ((count_above 2 17 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_19_18 : count 19 18 = 489 := by
  have h := count_rec 19 17 (by decide)
  rw [count_19_17, ((count_above 1 18 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_19_19 : count 19 19 = 490 := by
  have h := count_rec 19 18 (by decide)
  rw [count_19_18, ((count_above 0 19 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_20_0 : count 20 0 = 0 := by exact count_bound_zero 20 (by decide)

private theorem count_20_1 : count 20 1 = 1 := by
  have h := count_rec 20 0 (by decide)
  rw [count_20_0, count_19_1] at h
  exact h

private theorem count_20_2 : count 20 2 = 11 := by
  have h := count_rec 20 1 (by decide)
  rw [count_20_1, count_18_2] at h
  exact h

private theorem count_20_3 : count 20 3 = 44 := by
  have h := count_rec 20 2 (by decide)
  rw [count_20_2, count_17_3] at h
  exact h

private theorem count_20_4 : count 20 4 = 108 := by
  have h := count_rec 20 3 (by decide)
  rw [count_20_3, count_16_4] at h
  exact h

private theorem count_20_5 : count 20 5 = 192 := by
  have h := count_rec 20 4 (by decide)
  rw [count_20_4, count_15_5] at h
  exact h

private theorem count_20_6 : count 20 6 = 282 := by
  have h := count_rec 20 5 (by decide)
  rw [count_20_5, count_14_6] at h
  exact h

private theorem count_20_7 : count 20 7 = 364 := by
  have h := count_rec 20 6 (by decide)
  rw [count_20_6, count_13_7] at h
  exact h

private theorem count_20_8 : count 20 8 = 434 := by
  have h := count_rec 20 7 (by decide)
  rw [count_20_7, count_12_8] at h
  exact h

private theorem count_20_9 : count 20 9 = 488 := by
  have h := count_rec 20 8 (by decide)
  rw [count_20_8, count_11_9] at h
  exact h

private theorem count_20_10 : count 20 10 = 530 := by
  have h := count_rec 20 9 (by decide)
  rw [count_20_9, count_10_10] at h
  exact h

private theorem count_20_11 : count 20 11 = 560 := by
  have h := count_rec 20 10 (by decide)
  rw [count_20_10, ((count_above 9 11 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_20_12 : count 20 12 = 582 := by
  have h := count_rec 20 11 (by decide)
  rw [count_20_11, ((count_above 8 12 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_20_13 : count 20 13 = 597 := by
  have h := count_rec 20 12 (by decide)
  rw [count_20_12, ((count_above 7 13 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_20_14 : count 20 14 = 608 := by
  have h := count_rec 20 13 (by decide)
  rw [count_20_13, ((count_above 6 14 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_20_15 : count 20 15 = 615 := by
  have h := count_rec 20 14 (by decide)
  rw [count_20_14, ((count_above 5 15 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_20_16 : count 20 16 = 620 := by
  have h := count_rec 20 15 (by decide)
  rw [count_20_15, ((count_above 4 16 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_20_17 : count 20 17 = 623 := by
  have h := count_rec 20 16 (by decide)
  rw [count_20_16, ((count_above 3 17 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_20_18 : count 20 18 = 625 := by
  have h := count_rec 20 17 (by decide)
  rw [count_20_17, ((count_above 2 18 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_20_19 : count 20 19 = 626 := by
  have h := count_rec 20 18 (by decide)
  rw [count_20_18, ((count_above 1 19 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_20_20 : count 20 20 = 627 := by
  have h := count_rec 20 19 (by decide)
  rw [count_20_19, ((count_above 0 20 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_21_0 : count 21 0 = 0 := by exact count_bound_zero 21 (by decide)

private theorem count_21_1 : count 21 1 = 1 := by
  have h := count_rec 21 0 (by decide)
  rw [count_21_0, count_20_1] at h
  exact h

private theorem count_21_2 : count 21 2 = 11 := by
  have h := count_rec 21 1 (by decide)
  rw [count_21_1, count_19_2] at h
  exact h

private theorem count_21_3 : count 21 3 = 48 := by
  have h := count_rec 21 2 (by decide)
  rw [count_21_2, count_18_3] at h
  exact h

private theorem count_21_4 : count 21 4 = 120 := by
  have h := count_rec 21 3 (by decide)
  rw [count_21_3, count_17_4] at h
  exact h

private theorem count_21_5 : count 21 5 = 221 := by
  have h := count_rec 21 4 (by decide)
  rw [count_21_4, count_16_5] at h
  exact h

private theorem count_21_6 : count 21 6 = 331 := by
  have h := count_rec 21 5 (by decide)
  rw [count_21_5, count_15_6] at h
  exact h

private theorem count_21_7 : count 21 7 = 436 := by
  have h := count_rec 21 6 (by decide)
  rw [count_21_6, count_14_7] at h
  exact h

private theorem count_21_8 : count 21 8 = 525 := by
  have h := count_rec 21 7 (by decide)
  rw [count_21_7, count_13_8] at h
  exact h

private theorem count_21_9 : count 21 9 = 598 := by
  have h := count_rec 21 8 (by decide)
  rw [count_21_8, count_12_9] at h
  exact h

private theorem count_21_10 : count 21 10 = 653 := by
  have h := count_rec 21 9 (by decide)
  rw [count_21_9, count_11_10] at h
  exact h

private theorem count_21_11 : count 21 11 = 695 := by
  have h := count_rec 21 10 (by decide)
  rw [count_21_10, ((count_above 10 11 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_21_12 : count 21 12 = 725 := by
  have h := count_rec 21 11 (by decide)
  rw [count_21_11, ((count_above 9 12 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_21_13 : count 21 13 = 747 := by
  have h := count_rec 21 12 (by decide)
  rw [count_21_12, ((count_above 8 13 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_21_14 : count 21 14 = 762 := by
  have h := count_rec 21 13 (by decide)
  rw [count_21_13, ((count_above 7 14 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_21_15 : count 21 15 = 773 := by
  have h := count_rec 21 14 (by decide)
  rw [count_21_14, ((count_above 6 15 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_21_16 : count 21 16 = 780 := by
  have h := count_rec 21 15 (by decide)
  rw [count_21_15, ((count_above 5 16 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_21_17 : count 21 17 = 785 := by
  have h := count_rec 21 16 (by decide)
  rw [count_21_16, ((count_above 4 17 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_21_18 : count 21 18 = 788 := by
  have h := count_rec 21 17 (by decide)
  rw [count_21_17, ((count_above 3 18 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_21_19 : count 21 19 = 790 := by
  have h := count_rec 21 18 (by decide)
  rw [count_21_18, ((count_above 2 19 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_21_20 : count 21 20 = 791 := by
  have h := count_rec 21 19 (by decide)
  rw [count_21_19, ((count_above 1 20 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_21_21 : count 21 21 = 792 := by
  have h := count_rec 21 20 (by decide)
  rw [count_21_20, ((count_above 0 21 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_22_0 : count 22 0 = 0 := by exact count_bound_zero 22 (by decide)

private theorem count_22_1 : count 22 1 = 1 := by
  have h := count_rec 22 0 (by decide)
  rw [count_22_0, count_21_1] at h
  exact h

private theorem count_22_2 : count 22 2 = 12 := by
  have h := count_rec 22 1 (by decide)
  rw [count_22_1, count_20_2] at h
  exact h

private theorem count_22_3 : count 22 3 = 52 := by
  have h := count_rec 22 2 (by decide)
  rw [count_22_2, count_19_3] at h
  exact h

private theorem count_22_4 : count 22 4 = 136 := by
  have h := count_rec 22 3 (by decide)
  rw [count_22_3, count_18_4] at h
  exact h

private theorem count_22_5 : count 22 5 = 255 := by
  have h := count_rec 22 4 (by decide)
  rw [count_22_4, count_17_5] at h
  exact h

private theorem count_22_6 : count 22 6 = 391 := by
  have h := count_rec 22 5 (by decide)
  rw [count_22_5, count_16_6] at h
  exact h

private theorem count_22_7 : count 22 7 = 522 := by
  have h := count_rec 22 6 (by decide)
  rw [count_22_6, count_15_7] at h
  exact h

private theorem count_22_8 : count 22 8 = 638 := by
  have h := count_rec 22 7 (by decide)
  rw [count_22_7, count_14_8] at h
  exact h

private theorem count_22_9 : count 22 9 = 732 := by
  have h := count_rec 22 8 (by decide)
  rw [count_22_8, count_13_9] at h
  exact h

private theorem count_22_10 : count 22 10 = 807 := by
  have h := count_rec 22 9 (by decide)
  rw [count_22_9, count_12_10] at h
  exact h

private theorem count_22_11 : count 22 11 = 863 := by
  have h := count_rec 22 10 (by decide)
  rw [count_22_10, count_11_11] at h
  exact h

private theorem count_22_12 : count 22 12 = 905 := by
  have h := count_rec 22 11 (by decide)
  rw [count_22_11, ((count_above 10 12 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_22_13 : count 22 13 = 935 := by
  have h := count_rec 22 12 (by decide)
  rw [count_22_12, ((count_above 9 13 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_22_14 : count 22 14 = 957 := by
  have h := count_rec 22 13 (by decide)
  rw [count_22_13, ((count_above 8 14 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_22_15 : count 22 15 = 972 := by
  have h := count_rec 22 14 (by decide)
  rw [count_22_14, ((count_above 7 15 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_22_16 : count 22 16 = 983 := by
  have h := count_rec 22 15 (by decide)
  rw [count_22_15, ((count_above 6 16 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_22_17 : count 22 17 = 990 := by
  have h := count_rec 22 16 (by decide)
  rw [count_22_16, ((count_above 5 17 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_22_18 : count 22 18 = 995 := by
  have h := count_rec 22 17 (by decide)
  rw [count_22_17, ((count_above 4 18 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_22_19 : count 22 19 = 998 := by
  have h := count_rec 22 18 (by decide)
  rw [count_22_18, ((count_above 3 19 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_22_20 : count 22 20 = 1000 := by
  have h := count_rec 22 19 (by decide)
  rw [count_22_19, ((count_above 2 20 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_22_21 : count 22 21 = 1001 := by
  have h := count_rec 22 20 (by decide)
  rw [count_22_20, ((count_above 1 21 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_22_22 : count 22 22 = 1002 := by
  have h := count_rec 22 21 (by decide)
  rw [count_22_21, ((count_above 0 22 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_23_0 : count 23 0 = 0 := by exact count_bound_zero 23 (by decide)

private theorem count_23_1 : count 23 1 = 1 := by
  have h := count_rec 23 0 (by decide)
  rw [count_23_0, count_22_1] at h
  exact h

private theorem count_23_2 : count 23 2 = 12 := by
  have h := count_rec 23 1 (by decide)
  rw [count_23_1, count_21_2] at h
  exact h

private theorem count_23_3 : count 23 3 = 56 := by
  have h := count_rec 23 2 (by decide)
  rw [count_23_2, count_20_3] at h
  exact h

private theorem count_23_4 : count 23 4 = 150 := by
  have h := count_rec 23 3 (by decide)
  rw [count_23_3, count_19_4] at h
  exact h

private theorem count_23_5 : count 23 5 = 291 := by
  have h := count_rec 23 4 (by decide)
  rw [count_23_4, count_18_5] at h
  exact h

private theorem count_23_6 : count 23 6 = 454 := by
  have h := count_rec 23 5 (by decide)
  rw [count_23_5, count_17_6] at h
  exact h

private theorem count_23_7 : count 23 7 = 618 := by
  have h := count_rec 23 6 (by decide)
  rw [count_23_6, count_16_7] at h
  exact h

private theorem count_23_8 : count 23 8 = 764 := by
  have h := count_rec 23 7 (by decide)
  rw [count_23_7, count_15_8] at h
  exact h

private theorem count_23_9 : count 23 9 = 887 := by
  have h := count_rec 23 8 (by decide)
  rw [count_23_8, count_14_9] at h
  exact h

private theorem count_23_10 : count 23 10 = 984 := by
  have h := count_rec 23 9 (by decide)
  rw [count_23_9, count_13_10] at h
  exact h

private theorem count_23_11 : count 23 11 = 1060 := by
  have h := count_rec 23 10 (by decide)
  rw [count_23_10, count_12_11] at h
  exact h

private theorem count_23_12 : count 23 12 = 1116 := by
  have h := count_rec 23 11 (by decide)
  rw [count_23_11, ((count_above 11 12 (by decide)).trans count_11_11)] at h
  exact h

private theorem count_23_13 : count 23 13 = 1158 := by
  have h := count_rec 23 12 (by decide)
  rw [count_23_12, ((count_above 10 13 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_23_14 : count 23 14 = 1188 := by
  have h := count_rec 23 13 (by decide)
  rw [count_23_13, ((count_above 9 14 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_23_15 : count 23 15 = 1210 := by
  have h := count_rec 23 14 (by decide)
  rw [count_23_14, ((count_above 8 15 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_23_16 : count 23 16 = 1225 := by
  have h := count_rec 23 15 (by decide)
  rw [count_23_15, ((count_above 7 16 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_23_17 : count 23 17 = 1236 := by
  have h := count_rec 23 16 (by decide)
  rw [count_23_16, ((count_above 6 17 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_23_18 : count 23 18 = 1243 := by
  have h := count_rec 23 17 (by decide)
  rw [count_23_17, ((count_above 5 18 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_23_19 : count 23 19 = 1248 := by
  have h := count_rec 23 18 (by decide)
  rw [count_23_18, ((count_above 4 19 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_23_20 : count 23 20 = 1251 := by
  have h := count_rec 23 19 (by decide)
  rw [count_23_19, ((count_above 3 20 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_23_21 : count 23 21 = 1253 := by
  have h := count_rec 23 20 (by decide)
  rw [count_23_20, ((count_above 2 21 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_23_22 : count 23 22 = 1254 := by
  have h := count_rec 23 21 (by decide)
  rw [count_23_21, ((count_above 1 22 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_23_23 : count 23 23 = 1255 := by
  have h := count_rec 23 22 (by decide)
  rw [count_23_22, ((count_above 0 23 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_24_0 : count 24 0 = 0 := by exact count_bound_zero 24 (by decide)

private theorem count_24_1 : count 24 1 = 1 := by
  have h := count_rec 24 0 (by decide)
  rw [count_24_0, count_23_1] at h
  exact h

private theorem count_24_2 : count 24 2 = 13 := by
  have h := count_rec 24 1 (by decide)
  rw [count_24_1, count_22_2] at h
  exact h

private theorem count_24_3 : count 24 3 = 61 := by
  have h := count_rec 24 2 (by decide)
  rw [count_24_2, count_21_3] at h
  exact h

private theorem count_24_4 : count 24 4 = 169 := by
  have h := count_rec 24 3 (by decide)
  rw [count_24_3, count_20_4] at h
  exact h

private theorem count_24_5 : count 24 5 = 333 := by
  have h := count_rec 24 4 (by decide)
  rw [count_24_4, count_19_5] at h
  exact h

private theorem count_24_6 : count 24 6 = 532 := by
  have h := count_rec 24 5 (by decide)
  rw [count_24_5, count_18_6] at h
  exact h

private theorem count_24_7 : count 24 7 = 733 := by
  have h := count_rec 24 6 (by decide)
  rw [count_24_6, count_17_7] at h
  exact h

private theorem count_24_8 : count 24 8 = 919 := by
  have h := count_rec 24 7 (by decide)
  rw [count_24_7, count_16_8] at h
  exact h

private theorem count_24_9 : count 24 9 = 1076 := by
  have h := count_rec 24 8 (by decide)
  rw [count_24_8, count_15_9] at h
  exact h

private theorem count_24_10 : count 24 10 = 1204 := by
  have h := count_rec 24 9 (by decide)
  rw [count_24_9, count_14_10] at h
  exact h

private theorem count_24_11 : count 24 11 = 1303 := by
  have h := count_rec 24 10 (by decide)
  rw [count_24_10, count_13_11] at h
  exact h

private theorem count_24_12 : count 24 12 = 1380 := by
  have h := count_rec 24 11 (by decide)
  rw [count_24_11, count_12_12] at h
  exact h

private theorem count_24_13 : count 24 13 = 1436 := by
  have h := count_rec 24 12 (by decide)
  rw [count_24_12, ((count_above 11 13 (by decide)).trans count_11_11)] at h
  exact h

private theorem count_24_14 : count 24 14 = 1478 := by
  have h := count_rec 24 13 (by decide)
  rw [count_24_13, ((count_above 10 14 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_24_15 : count 24 15 = 1508 := by
  have h := count_rec 24 14 (by decide)
  rw [count_24_14, ((count_above 9 15 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_24_16 : count 24 16 = 1530 := by
  have h := count_rec 24 15 (by decide)
  rw [count_24_15, ((count_above 8 16 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_24_17 : count 24 17 = 1545 := by
  have h := count_rec 24 16 (by decide)
  rw [count_24_16, ((count_above 7 17 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_24_18 : count 24 18 = 1556 := by
  have h := count_rec 24 17 (by decide)
  rw [count_24_17, ((count_above 6 18 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_24_19 : count 24 19 = 1563 := by
  have h := count_rec 24 18 (by decide)
  rw [count_24_18, ((count_above 5 19 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_24_20 : count 24 20 = 1568 := by
  have h := count_rec 24 19 (by decide)
  rw [count_24_19, ((count_above 4 20 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_24_21 : count 24 21 = 1571 := by
  have h := count_rec 24 20 (by decide)
  rw [count_24_20, ((count_above 3 21 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_24_22 : count 24 22 = 1573 := by
  have h := count_rec 24 21 (by decide)
  rw [count_24_21, ((count_above 2 22 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_24_23 : count 24 23 = 1574 := by
  have h := count_rec 24 22 (by decide)
  rw [count_24_22, ((count_above 1 23 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_24_24 : count 24 24 = 1575 := by
  have h := count_rec 24 23 (by decide)
  rw [count_24_23, ((count_above 0 24 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_25_0 : count 25 0 = 0 := by exact count_bound_zero 25 (by decide)

private theorem count_25_1 : count 25 1 = 1 := by
  have h := count_rec 25 0 (by decide)
  rw [count_25_0, count_24_1] at h
  exact h

private theorem count_25_2 : count 25 2 = 13 := by
  have h := count_rec 25 1 (by decide)
  rw [count_25_1, count_23_2] at h
  exact h

private theorem count_25_3 : count 25 3 = 65 := by
  have h := count_rec 25 2 (by decide)
  rw [count_25_2, count_22_3] at h
  exact h

private theorem count_25_4 : count 25 4 = 185 := by
  have h := count_rec 25 3 (by decide)
  rw [count_25_3, count_21_4] at h
  exact h

private theorem count_25_5 : count 25 5 = 377 := by
  have h := count_rec 25 4 (by decide)
  rw [count_25_4, count_20_5] at h
  exact h

private theorem count_25_6 : count 25 6 = 612 := by
  have h := count_rec 25 5 (by decide)
  rw [count_25_5, count_19_6] at h
  exact h

private theorem count_25_7 : count 25 7 = 860 := by
  have h := count_rec 25 6 (by decide)
  rw [count_25_6, count_18_7] at h
  exact h

private theorem count_25_8 : count 25 8 = 1090 := by
  have h := count_rec 25 7 (by decide)
  rw [count_25_7, count_17_8] at h
  exact h

private theorem count_25_9 : count 25 9 = 1291 := by
  have h := count_rec 25 8 (by decide)
  rw [count_25_8, count_16_9] at h
  exact h

private theorem count_25_10 : count 25 10 = 1455 := by
  have h := count_rec 25 9 (by decide)
  rw [count_25_9, count_15_10] at h
  exact h

private theorem count_25_11 : count 25 11 = 1586 := by
  have h := count_rec 25 10 (by decide)
  rw [count_25_10, count_14_11] at h
  exact h

private theorem count_25_12 : count 25 12 = 1686 := by
  have h := count_rec 25 11 (by decide)
  rw [count_25_11, count_13_12] at h
  exact h

private theorem count_25_13 : count 25 13 = 1763 := by
  have h := count_rec 25 12 (by decide)
  rw [count_25_12, ((count_above 12 13 (by decide)).trans count_12_12)] at h
  exact h

private theorem count_25_14 : count 25 14 = 1819 := by
  have h := count_rec 25 13 (by decide)
  rw [count_25_13, ((count_above 11 14 (by decide)).trans count_11_11)] at h
  exact h

private theorem count_25_15 : count 25 15 = 1861 := by
  have h := count_rec 25 14 (by decide)
  rw [count_25_14, ((count_above 10 15 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_25_16 : count 25 16 = 1891 := by
  have h := count_rec 25 15 (by decide)
  rw [count_25_15, ((count_above 9 16 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_25_17 : count 25 17 = 1913 := by
  have h := count_rec 25 16 (by decide)
  rw [count_25_16, ((count_above 8 17 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_25_18 : count 25 18 = 1928 := by
  have h := count_rec 25 17 (by decide)
  rw [count_25_17, ((count_above 7 18 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_25_19 : count 25 19 = 1939 := by
  have h := count_rec 25 18 (by decide)
  rw [count_25_18, ((count_above 6 19 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_25_20 : count 25 20 = 1946 := by
  have h := count_rec 25 19 (by decide)
  rw [count_25_19, ((count_above 5 20 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_25_21 : count 25 21 = 1951 := by
  have h := count_rec 25 20 (by decide)
  rw [count_25_20, ((count_above 4 21 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_25_22 : count 25 22 = 1954 := by
  have h := count_rec 25 21 (by decide)
  rw [count_25_21, ((count_above 3 22 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_25_23 : count 25 23 = 1956 := by
  have h := count_rec 25 22 (by decide)
  rw [count_25_22, ((count_above 2 23 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_25_24 : count 25 24 = 1957 := by
  have h := count_rec 25 23 (by decide)
  rw [count_25_23, ((count_above 1 24 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_25_25 : count 25 25 = 1958 := by
  have h := count_rec 25 24 (by decide)
  rw [count_25_24, ((count_above 0 25 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_26_0 : count 26 0 = 0 := by exact count_bound_zero 26 (by decide)

private theorem count_26_1 : count 26 1 = 1 := by
  have h := count_rec 26 0 (by decide)
  rw [count_26_0, count_25_1] at h
  exact h

private theorem count_26_2 : count 26 2 = 14 := by
  have h := count_rec 26 1 (by decide)
  rw [count_26_1, count_24_2] at h
  exact h

private theorem count_26_3 : count 26 3 = 70 := by
  have h := count_rec 26 2 (by decide)
  rw [count_26_2, count_23_3] at h
  exact h

private theorem count_26_4 : count 26 4 = 206 := by
  have h := count_rec 26 3 (by decide)
  rw [count_26_3, count_22_4] at h
  exact h

private theorem count_26_5 : count 26 5 = 427 := by
  have h := count_rec 26 4 (by decide)
  rw [count_26_4, count_21_5] at h
  exact h

private theorem count_26_6 : count 26 6 = 709 := by
  have h := count_rec 26 5 (by decide)
  rw [count_26_5, count_20_6] at h
  exact h

private theorem count_26_7 : count 26 7 = 1009 := by
  have h := count_rec 26 6 (by decide)
  rw [count_26_6, count_19_7] at h
  exact h

private theorem count_26_8 : count 26 8 = 1297 := by
  have h := count_rec 26 7 (by decide)
  rw [count_26_7, count_18_8] at h
  exact h

private theorem count_26_9 : count 26 9 = 1549 := by
  have h := count_rec 26 8 (by decide)
  rw [count_26_8, count_17_9] at h
  exact h

private theorem count_26_10 : count 26 10 = 1761 := by
  have h := count_rec 26 9 (by decide)
  rw [count_26_9, count_16_10] at h
  exact h

private theorem count_26_11 : count 26 11 = 1930 := by
  have h := count_rec 26 10 (by decide)
  rw [count_26_10, count_15_11] at h
  exact h

private theorem count_26_12 : count 26 12 = 2063 := by
  have h := count_rec 26 11 (by decide)
  rw [count_26_11, count_14_12] at h
  exact h

private theorem count_26_13 : count 26 13 = 2164 := by
  have h := count_rec 26 12 (by decide)
  rw [count_26_12, count_13_13] at h
  exact h

private theorem count_26_14 : count 26 14 = 2241 := by
  have h := count_rec 26 13 (by decide)
  rw [count_26_13, ((count_above 12 14 (by decide)).trans count_12_12)] at h
  exact h

private theorem count_26_15 : count 26 15 = 2297 := by
  have h := count_rec 26 14 (by decide)
  rw [count_26_14, ((count_above 11 15 (by decide)).trans count_11_11)] at h
  exact h

private theorem count_26_16 : count 26 16 = 2339 := by
  have h := count_rec 26 15 (by decide)
  rw [count_26_15, ((count_above 10 16 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_26_17 : count 26 17 = 2369 := by
  have h := count_rec 26 16 (by decide)
  rw [count_26_16, ((count_above 9 17 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_26_18 : count 26 18 = 2391 := by
  have h := count_rec 26 17 (by decide)
  rw [count_26_17, ((count_above 8 18 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_26_19 : count 26 19 = 2406 := by
  have h := count_rec 26 18 (by decide)
  rw [count_26_18, ((count_above 7 19 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_26_20 : count 26 20 = 2417 := by
  have h := count_rec 26 19 (by decide)
  rw [count_26_19, ((count_above 6 20 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_26_21 : count 26 21 = 2424 := by
  have h := count_rec 26 20 (by decide)
  rw [count_26_20, ((count_above 5 21 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_26_22 : count 26 22 = 2429 := by
  have h := count_rec 26 21 (by decide)
  rw [count_26_21, ((count_above 4 22 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_26_23 : count 26 23 = 2432 := by
  have h := count_rec 26 22 (by decide)
  rw [count_26_22, ((count_above 3 23 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_26_24 : count 26 24 = 2434 := by
  have h := count_rec 26 23 (by decide)
  rw [count_26_23, ((count_above 2 24 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_26_25 : count 26 25 = 2435 := by
  have h := count_rec 26 24 (by decide)
  rw [count_26_24, ((count_above 1 25 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_26_26 : count 26 26 = 2436 := by
  have h := count_rec 26 25 (by decide)
  rw [count_26_25, ((count_above 0 26 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_27_0 : count 27 0 = 0 := by exact count_bound_zero 27 (by decide)

private theorem count_27_1 : count 27 1 = 1 := by
  have h := count_rec 27 0 (by decide)
  rw [count_27_0, count_26_1] at h
  exact h

private theorem count_27_2 : count 27 2 = 14 := by
  have h := count_rec 27 1 (by decide)
  rw [count_27_1, count_25_2] at h
  exact h

private theorem count_27_3 : count 27 3 = 75 := by
  have h := count_rec 27 2 (by decide)
  rw [count_27_2, count_24_3] at h
  exact h

private theorem count_27_4 : count 27 4 = 225 := by
  have h := count_rec 27 3 (by decide)
  rw [count_27_3, count_23_4] at h
  exact h

private theorem count_27_5 : count 27 5 = 480 := by
  have h := count_rec 27 4 (by decide)
  rw [count_27_4, count_22_5] at h
  exact h

private theorem count_27_6 : count 27 6 = 811 := by
  have h := count_rec 27 5 (by decide)
  rw [count_27_5, count_21_6] at h
  exact h

private theorem count_27_7 : count 27 7 = 1175 := by
  have h := count_rec 27 6 (by decide)
  rw [count_27_6, count_20_7] at h
  exact h

private theorem count_27_8 : count 27 8 = 1527 := by
  have h := count_rec 27 7 (by decide)
  rw [count_27_7, count_19_8] at h
  exact h

private theorem count_27_9 : count 27 9 = 1845 := by
  have h := count_rec 27 8 (by decide)
  rw [count_27_8, count_18_9] at h
  exact h

private theorem count_27_10 : count 27 10 = 2112 := by
  have h := count_rec 27 9 (by decide)
  rw [count_27_9, count_17_10] at h
  exact h

private theorem count_27_11 : count 27 11 = 2331 := by
  have h := count_rec 27 10 (by decide)
  rw [count_27_10, count_16_11] at h
  exact h

private theorem count_27_12 : count 27 12 = 2503 := by
  have h := count_rec 27 11 (by decide)
  rw [count_27_11, count_15_12] at h
  exact h

private theorem count_27_13 : count 27 13 = 2637 := by
  have h := count_rec 27 12 (by decide)
  rw [count_27_12, count_14_13] at h
  exact h

private theorem count_27_14 : count 27 14 = 2738 := by
  have h := count_rec 27 13 (by decide)
  rw [count_27_13, ((count_above 13 14 (by decide)).trans count_13_13)] at h
  exact h

private theorem count_27_15 : count 27 15 = 2815 := by
  have h := count_rec 27 14 (by decide)
  rw [count_27_14, ((count_above 12 15 (by decide)).trans count_12_12)] at h
  exact h

private theorem count_27_16 : count 27 16 = 2871 := by
  have h := count_rec 27 15 (by decide)
  rw [count_27_15, ((count_above 11 16 (by decide)).trans count_11_11)] at h
  exact h

private theorem count_27_17 : count 27 17 = 2913 := by
  have h := count_rec 27 16 (by decide)
  rw [count_27_16, ((count_above 10 17 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_27_18 : count 27 18 = 2943 := by
  have h := count_rec 27 17 (by decide)
  rw [count_27_17, ((count_above 9 18 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_27_19 : count 27 19 = 2965 := by
  have h := count_rec 27 18 (by decide)
  rw [count_27_18, ((count_above 8 19 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_27_20 : count 27 20 = 2980 := by
  have h := count_rec 27 19 (by decide)
  rw [count_27_19, ((count_above 7 20 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_27_21 : count 27 21 = 2991 := by
  have h := count_rec 27 20 (by decide)
  rw [count_27_20, ((count_above 6 21 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_27_22 : count 27 22 = 2998 := by
  have h := count_rec 27 21 (by decide)
  rw [count_27_21, ((count_above 5 22 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_27_23 : count 27 23 = 3003 := by
  have h := count_rec 27 22 (by decide)
  rw [count_27_22, ((count_above 4 23 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_27_24 : count 27 24 = 3006 := by
  have h := count_rec 27 23 (by decide)
  rw [count_27_23, ((count_above 3 24 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_27_25 : count 27 25 = 3008 := by
  have h := count_rec 27 24 (by decide)
  rw [count_27_24, ((count_above 2 25 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_27_26 : count 27 26 = 3009 := by
  have h := count_rec 27 25 (by decide)
  rw [count_27_25, ((count_above 1 26 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_27_27 : count 27 27 = 3010 := by
  have h := count_rec 27 26 (by decide)
  rw [count_27_26, ((count_above 0 27 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_28_0 : count 28 0 = 0 := by exact count_bound_zero 28 (by decide)

private theorem count_28_1 : count 28 1 = 1 := by
  have h := count_rec 28 0 (by decide)
  rw [count_28_0, count_27_1] at h
  exact h

private theorem count_28_2 : count 28 2 = 15 := by
  have h := count_rec 28 1 (by decide)
  rw [count_28_1, count_26_2] at h
  exact h

private theorem count_28_3 : count 28 3 = 80 := by
  have h := count_rec 28 2 (by decide)
  rw [count_28_2, count_25_3] at h
  exact h

private theorem count_28_4 : count 28 4 = 249 := by
  have h := count_rec 28 3 (by decide)
  rw [count_28_3, count_24_4] at h
  exact h

private theorem count_28_5 : count 28 5 = 540 := by
  have h := count_rec 28 4 (by decide)
  rw [count_28_4, count_23_5] at h
  exact h

private theorem count_28_6 : count 28 6 = 931 := by
  have h := count_rec 28 5 (by decide)
  rw [count_28_5, count_22_6] at h
  exact h

private theorem count_28_7 : count 28 7 = 1367 := by
  have h := count_rec 28 6 (by decide)
  rw [count_28_6, count_21_7] at h
  exact h

private theorem count_28_8 : count 28 8 = 1801 := by
  have h := count_rec 28 7 (by decide)
  rw [count_28_7, count_20_8] at h
  exact h

private theorem count_28_9 : count 28 9 = 2194 := by
  have h := count_rec 28 8 (by decide)
  rw [count_28_8, count_19_9] at h
  exact h

private theorem count_28_10 : count 28 10 = 2534 := by
  have h := count_rec 28 9 (by decide)
  rw [count_28_9, count_18_10] at h
  exact h

private theorem count_28_11 : count 28 11 = 2812 := by
  have h := count_rec 28 10 (by decide)
  rw [count_28_10, count_17_11] at h
  exact h

private theorem count_28_12 : count 28 12 = 3036 := by
  have h := count_rec 28 11 (by decide)
  rw [count_28_11, count_16_12] at h
  exact h

private theorem count_28_13 : count 28 13 = 3210 := by
  have h := count_rec 28 12 (by decide)
  rw [count_28_12, count_15_13] at h
  exact h

private theorem count_28_14 : count 28 14 = 3345 := by
  have h := count_rec 28 13 (by decide)
  rw [count_28_13, count_14_14] at h
  exact h

private theorem count_28_15 : count 28 15 = 3446 := by
  have h := count_rec 28 14 (by decide)
  rw [count_28_14, ((count_above 13 15 (by decide)).trans count_13_13)] at h
  exact h

private theorem count_28_16 : count 28 16 = 3523 := by
  have h := count_rec 28 15 (by decide)
  rw [count_28_15, ((count_above 12 16 (by decide)).trans count_12_12)] at h
  exact h

private theorem count_28_17 : count 28 17 = 3579 := by
  have h := count_rec 28 16 (by decide)
  rw [count_28_16, ((count_above 11 17 (by decide)).trans count_11_11)] at h
  exact h

private theorem count_28_18 : count 28 18 = 3621 := by
  have h := count_rec 28 17 (by decide)
  rw [count_28_17, ((count_above 10 18 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_28_19 : count 28 19 = 3651 := by
  have h := count_rec 28 18 (by decide)
  rw [count_28_18, ((count_above 9 19 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_28_20 : count 28 20 = 3673 := by
  have h := count_rec 28 19 (by decide)
  rw [count_28_19, ((count_above 8 20 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_28_21 : count 28 21 = 3688 := by
  have h := count_rec 28 20 (by decide)
  rw [count_28_20, ((count_above 7 21 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_28_22 : count 28 22 = 3699 := by
  have h := count_rec 28 21 (by decide)
  rw [count_28_21, ((count_above 6 22 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_28_23 : count 28 23 = 3706 := by
  have h := count_rec 28 22 (by decide)
  rw [count_28_22, ((count_above 5 23 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_28_24 : count 28 24 = 3711 := by
  have h := count_rec 28 23 (by decide)
  rw [count_28_23, ((count_above 4 24 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_28_25 : count 28 25 = 3714 := by
  have h := count_rec 28 24 (by decide)
  rw [count_28_24, ((count_above 3 25 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_28_26 : count 28 26 = 3716 := by
  have h := count_rec 28 25 (by decide)
  rw [count_28_25, ((count_above 2 26 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_28_27 : count 28 27 = 3717 := by
  have h := count_rec 28 26 (by decide)
  rw [count_28_26, ((count_above 1 27 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_28_28 : count 28 28 = 3718 := by
  have h := count_rec 28 27 (by decide)
  rw [count_28_27, ((count_above 0 28 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_29_0 : count 29 0 = 0 := by exact count_bound_zero 29 (by decide)

private theorem count_29_1 : count 29 1 = 1 := by
  have h := count_rec 29 0 (by decide)
  rw [count_29_0, count_28_1] at h
  exact h

private theorem count_29_2 : count 29 2 = 15 := by
  have h := count_rec 29 1 (by decide)
  rw [count_29_1, count_27_2] at h
  exact h

private theorem count_29_3 : count 29 3 = 85 := by
  have h := count_rec 29 2 (by decide)
  rw [count_29_2, count_26_3] at h
  exact h

private theorem count_29_4 : count 29 4 = 270 := by
  have h := count_rec 29 3 (by decide)
  rw [count_29_3, count_25_4] at h
  exact h

private theorem count_29_5 : count 29 5 = 603 := by
  have h := count_rec 29 4 (by decide)
  rw [count_29_4, count_24_5] at h
  exact h

private theorem count_29_6 : count 29 6 = 1057 := by
  have h := count_rec 29 5 (by decide)
  rw [count_29_5, count_23_6] at h
  exact h

private theorem count_29_7 : count 29 7 = 1579 := by
  have h := count_rec 29 6 (by decide)
  rw [count_29_6, count_22_7] at h
  exact h

private theorem count_29_8 : count 29 8 = 2104 := by
  have h := count_rec 29 7 (by decide)
  rw [count_29_7, count_21_8] at h
  exact h

private theorem count_29_9 : count 29 9 = 2592 := by
  have h := count_rec 29 8 (by decide)
  rw [count_29_8, count_20_9] at h
  exact h

private theorem count_29_10 : count 29 10 = 3015 := by
  have h := count_rec 29 9 (by decide)
  rw [count_29_9, count_19_10] at h
  exact h

private theorem count_29_11 : count 29 11 = 3370 := by
  have h := count_rec 29 10 (by decide)
  rw [count_29_10, count_18_11] at h
  exact h

private theorem count_29_12 : count 29 12 = 3655 := by
  have h := count_rec 29 11 (by decide)
  rw [count_29_11, count_17_12] at h
  exact h

private theorem count_29_13 : count 29 13 = 3882 := by
  have h := count_rec 29 12 (by decide)
  rw [count_29_12, count_16_13] at h
  exact h

private theorem count_29_14 : count 29 14 = 4057 := by
  have h := count_rec 29 13 (by decide)
  rw [count_29_13, count_15_14] at h
  exact h

private theorem count_29_15 : count 29 15 = 4192 := by
  have h := count_rec 29 14 (by decide)
  rw [count_29_14, ((count_above 14 15 (by decide)).trans count_14_14)] at h
  exact h

private theorem count_29_16 : count 29 16 = 4293 := by
  have h := count_rec 29 15 (by decide)
  rw [count_29_15, ((count_above 13 16 (by decide)).trans count_13_13)] at h
  exact h

private theorem count_29_17 : count 29 17 = 4370 := by
  have h := count_rec 29 16 (by decide)
  rw [count_29_16, ((count_above 12 17 (by decide)).trans count_12_12)] at h
  exact h

private theorem count_29_18 : count 29 18 = 4426 := by
  have h := count_rec 29 17 (by decide)
  rw [count_29_17, ((count_above 11 18 (by decide)).trans count_11_11)] at h
  exact h

private theorem count_29_19 : count 29 19 = 4468 := by
  have h := count_rec 29 18 (by decide)
  rw [count_29_18, ((count_above 10 19 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_29_20 : count 29 20 = 4498 := by
  have h := count_rec 29 19 (by decide)
  rw [count_29_19, ((count_above 9 20 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_29_21 : count 29 21 = 4520 := by
  have h := count_rec 29 20 (by decide)
  rw [count_29_20, ((count_above 8 21 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_29_22 : count 29 22 = 4535 := by
  have h := count_rec 29 21 (by decide)
  rw [count_29_21, ((count_above 7 22 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_29_23 : count 29 23 = 4546 := by
  have h := count_rec 29 22 (by decide)
  rw [count_29_22, ((count_above 6 23 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_29_24 : count 29 24 = 4553 := by
  have h := count_rec 29 23 (by decide)
  rw [count_29_23, ((count_above 5 24 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_29_25 : count 29 25 = 4558 := by
  have h := count_rec 29 24 (by decide)
  rw [count_29_24, ((count_above 4 25 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_29_26 : count 29 26 = 4561 := by
  have h := count_rec 29 25 (by decide)
  rw [count_29_25, ((count_above 3 26 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_29_27 : count 29 27 = 4563 := by
  have h := count_rec 29 26 (by decide)
  rw [count_29_26, ((count_above 2 27 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_29_28 : count 29 28 = 4564 := by
  have h := count_rec 29 27 (by decide)
  rw [count_29_27, ((count_above 1 28 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_29_29 : count 29 29 = 4565 := by
  have h := count_rec 29 28 (by decide)
  rw [count_29_28, ((count_above 0 29 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_30_0 : count 30 0 = 0 := by exact count_bound_zero 30 (by decide)

private theorem count_30_1 : count 30 1 = 1 := by
  have h := count_rec 30 0 (by decide)
  rw [count_30_0, count_29_1] at h
  exact h

private theorem count_30_2 : count 30 2 = 16 := by
  have h := count_rec 30 1 (by decide)
  rw [count_30_1, count_28_2] at h
  exact h

private theorem count_30_3 : count 30 3 = 91 := by
  have h := count_rec 30 2 (by decide)
  rw [count_30_2, count_27_3] at h
  exact h

private theorem count_30_4 : count 30 4 = 297 := by
  have h := count_rec 30 3 (by decide)
  rw [count_30_3, count_26_4] at h
  exact h

private theorem count_30_5 : count 30 5 = 674 := by
  have h := count_rec 30 4 (by decide)
  rw [count_30_4, count_25_5] at h
  exact h

private theorem count_30_6 : count 30 6 = 1206 := by
  have h := count_rec 30 5 (by decide)
  rw [count_30_5, count_24_6] at h
  exact h

private theorem count_30_7 : count 30 7 = 1824 := by
  have h := count_rec 30 6 (by decide)
  rw [count_30_6, count_23_7] at h
  exact h

private theorem count_30_8 : count 30 8 = 2462 := by
  have h := count_rec 30 7 (by decide)
  rw [count_30_7, count_22_8] at h
  exact h

private theorem count_30_9 : count 30 9 = 3060 := by
  have h := count_rec 30 8 (by decide)
  rw [count_30_8, count_21_9] at h
  exact h

private theorem count_30_10 : count 30 10 = 3590 := by
  have h := count_rec 30 9 (by decide)
  rw [count_30_9, count_20_10] at h
  exact h

private theorem count_30_11 : count 30 11 = 4035 := by
  have h := count_rec 30 10 (by decide)
  rw [count_30_10, count_19_11] at h
  exact h

private theorem count_30_12 : count 30 12 = 4401 := by
  have h := count_rec 30 11 (by decide)
  rw [count_30_11, count_18_12] at h
  exact h

private theorem count_30_13 : count 30 13 = 4691 := by
  have h := count_rec 30 12 (by decide)
  rw [count_30_12, count_17_13] at h
  exact h

private theorem count_30_14 : count 30 14 = 4920 := by
  have h := count_rec 30 13 (by decide)
  rw [count_30_13, count_16_14] at h
  exact h

private theorem count_30_15 : count 30 15 = 5096 := by
  have h := count_rec 30 14 (by decide)
  rw [count_30_14, count_15_15] at h
  exact h

private theorem count_30_16 : count 30 16 = 5231 := by
  have h := count_rec 30 15 (by decide)
  rw [count_30_15, ((count_above 14 16 (by decide)).trans count_14_14)] at h
  exact h

private theorem count_30_17 : count 30 17 = 5332 := by
  have h := count_rec 30 16 (by decide)
  rw [count_30_16, ((count_above 13 17 (by decide)).trans count_13_13)] at h
  exact h

private theorem count_30_18 : count 30 18 = 5409 := by
  have h := count_rec 30 17 (by decide)
  rw [count_30_17, ((count_above 12 18 (by decide)).trans count_12_12)] at h
  exact h

private theorem count_30_19 : count 30 19 = 5465 := by
  have h := count_rec 30 18 (by decide)
  rw [count_30_18, ((count_above 11 19 (by decide)).trans count_11_11)] at h
  exact h

private theorem count_30_20 : count 30 20 = 5507 := by
  have h := count_rec 30 19 (by decide)
  rw [count_30_19, ((count_above 10 20 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_30_21 : count 30 21 = 5537 := by
  have h := count_rec 30 20 (by decide)
  rw [count_30_20, ((count_above 9 21 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_30_22 : count 30 22 = 5559 := by
  have h := count_rec 30 21 (by decide)
  rw [count_30_21, ((count_above 8 22 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_30_23 : count 30 23 = 5574 := by
  have h := count_rec 30 22 (by decide)
  rw [count_30_22, ((count_above 7 23 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_30_24 : count 30 24 = 5585 := by
  have h := count_rec 30 23 (by decide)
  rw [count_30_23, ((count_above 6 24 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_30_25 : count 30 25 = 5592 := by
  have h := count_rec 30 24 (by decide)
  rw [count_30_24, ((count_above 5 25 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_30_26 : count 30 26 = 5597 := by
  have h := count_rec 30 25 (by decide)
  rw [count_30_25, ((count_above 4 26 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_30_27 : count 30 27 = 5600 := by
  have h := count_rec 30 26 (by decide)
  rw [count_30_26, ((count_above 3 27 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_30_28 : count 30 28 = 5602 := by
  have h := count_rec 30 27 (by decide)
  rw [count_30_27, ((count_above 2 28 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_30_29 : count 30 29 = 5603 := by
  have h := count_rec 30 28 (by decide)
  rw [count_30_28, ((count_above 1 29 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_30_30 : count 30 30 = 5604 := by
  have h := count_rec 30 29 (by decide)
  rw [count_30_29, ((count_above 0 30 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_31_0 : count 31 0 = 0 := by exact count_bound_zero 31 (by decide)

private theorem count_31_1 : count 31 1 = 1 := by
  have h := count_rec 31 0 (by decide)
  rw [count_31_0, count_30_1] at h
  exact h

private theorem count_31_2 : count 31 2 = 16 := by
  have h := count_rec 31 1 (by decide)
  rw [count_31_1, count_29_2] at h
  exact h

private theorem count_31_3 : count 31 3 = 96 := by
  have h := count_rec 31 2 (by decide)
  rw [count_31_2, count_28_3] at h
  exact h

private theorem count_31_4 : count 31 4 = 321 := by
  have h := count_rec 31 3 (by decide)
  rw [count_31_3, count_27_4] at h
  exact h

private theorem count_31_5 : count 31 5 = 748 := by
  have h := count_rec 31 4 (by decide)
  rw [count_31_4, count_26_5] at h
  exact h

private theorem count_31_6 : count 31 6 = 1360 := by
  have h := count_rec 31 5 (by decide)
  rw [count_31_5, count_25_6] at h
  exact h

private theorem count_31_7 : count 31 7 = 2093 := by
  have h := count_rec 31 6 (by decide)
  rw [count_31_6, count_24_7] at h
  exact h

private theorem count_31_8 : count 31 8 = 2857 := by
  have h := count_rec 31 7 (by decide)
  rw [count_31_7, count_23_8] at h
  exact h

private theorem count_31_9 : count 31 9 = 3589 := by
  have h := count_rec 31 8 (by decide)
  rw [count_31_8, count_22_9] at h
  exact h

private theorem count_31_10 : count 31 10 = 4242 := by
  have h := count_rec 31 9 (by decide)
  rw [count_31_9, count_21_10] at h
  exact h

private theorem count_31_11 : count 31 11 = 4802 := by
  have h := count_rec 31 10 (by decide)
  rw [count_31_10, count_20_11] at h
  exact h

private theorem count_31_12 : count 31 12 = 5262 := by
  have h := count_rec 31 11 (by decide)
  rw [count_31_11, count_19_12] at h
  exact h

private theorem count_31_13 : count 31 13 = 5635 := by
  have h := count_rec 31 12 (by decide)
  rw [count_31_12, count_18_13] at h
  exact h

private theorem count_31_14 : count 31 14 = 5928 := by
  have h := count_rec 31 13 (by decide)
  rw [count_31_13, count_17_14] at h
  exact h

private theorem count_31_15 : count 31 15 = 6158 := by
  have h := count_rec 31 14 (by decide)
  rw [count_31_14, count_16_15] at h
  exact h

private theorem count_31_16 : count 31 16 = 6334 := by
  have h := count_rec 31 15 (by decide)
  rw [count_31_15, ((count_above 15 16 (by decide)).trans count_15_15)] at h
  exact h

private theorem count_31_17 : count 31 17 = 6469 := by
  have h := count_rec 31 16 (by decide)
  rw [count_31_16, ((count_above 14 17 (by decide)).trans count_14_14)] at h
  exact h

private theorem count_31_18 : count 31 18 = 6570 := by
  have h := count_rec 31 17 (by decide)
  rw [count_31_17, ((count_above 13 18 (by decide)).trans count_13_13)] at h
  exact h

private theorem count_31_19 : count 31 19 = 6647 := by
  have h := count_rec 31 18 (by decide)
  rw [count_31_18, ((count_above 12 19 (by decide)).trans count_12_12)] at h
  exact h

private theorem count_31_20 : count 31 20 = 6703 := by
  have h := count_rec 31 19 (by decide)
  rw [count_31_19, ((count_above 11 20 (by decide)).trans count_11_11)] at h
  exact h

private theorem count_31_21 : count 31 21 = 6745 := by
  have h := count_rec 31 20 (by decide)
  rw [count_31_20, ((count_above 10 21 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_31_22 : count 31 22 = 6775 := by
  have h := count_rec 31 21 (by decide)
  rw [count_31_21, ((count_above 9 22 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_31_23 : count 31 23 = 6797 := by
  have h := count_rec 31 22 (by decide)
  rw [count_31_22, ((count_above 8 23 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_31_24 : count 31 24 = 6812 := by
  have h := count_rec 31 23 (by decide)
  rw [count_31_23, ((count_above 7 24 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_31_25 : count 31 25 = 6823 := by
  have h := count_rec 31 24 (by decide)
  rw [count_31_24, ((count_above 6 25 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_31_26 : count 31 26 = 6830 := by
  have h := count_rec 31 25 (by decide)
  rw [count_31_25, ((count_above 5 26 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_31_27 : count 31 27 = 6835 := by
  have h := count_rec 31 26 (by decide)
  rw [count_31_26, ((count_above 4 27 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_31_28 : count 31 28 = 6838 := by
  have h := count_rec 31 27 (by decide)
  rw [count_31_27, ((count_above 3 28 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_31_29 : count 31 29 = 6840 := by
  have h := count_rec 31 28 (by decide)
  rw [count_31_28, ((count_above 2 29 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_31_30 : count 31 30 = 6841 := by
  have h := count_rec 31 29 (by decide)
  rw [count_31_29, ((count_above 1 30 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_31_31 : count 31 31 = 6842 := by
  have h := count_rec 31 30 (by decide)
  rw [count_31_30, ((count_above 0 31 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_32_0 : count 32 0 = 0 := by exact count_bound_zero 32 (by decide)

private theorem count_32_1 : count 32 1 = 1 := by
  have h := count_rec 32 0 (by decide)
  rw [count_32_0, count_31_1] at h
  exact h

private theorem count_32_2 : count 32 2 = 17 := by
  have h := count_rec 32 1 (by decide)
  rw [count_32_1, count_30_2] at h
  exact h

private theorem count_32_3 : count 32 3 = 102 := by
  have h := count_rec 32 2 (by decide)
  rw [count_32_2, count_29_3] at h
  exact h

private theorem count_32_4 : count 32 4 = 351 := by
  have h := count_rec 32 3 (by decide)
  rw [count_32_3, count_28_4] at h
  exact h

private theorem count_32_5 : count 32 5 = 831 := by
  have h := count_rec 32 4 (by decide)
  rw [count_32_4, count_27_5] at h
  exact h

private theorem count_32_6 : count 32 6 = 1540 := by
  have h := count_rec 32 5 (by decide)
  rw [count_32_5, count_26_6] at h
  exact h

private theorem count_32_7 : count 32 7 = 2400 := by
  have h := count_rec 32 6 (by decide)
  rw [count_32_6, count_25_7] at h
  exact h

private theorem count_32_8 : count 32 8 = 3319 := by
  have h := count_rec 32 7 (by decide)
  rw [count_32_7, count_24_8] at h
  exact h

private theorem count_32_9 : count 32 9 = 4206 := by
  have h := count_rec 32 8 (by decide)
  rw [count_32_8, count_23_9] at h
  exact h

private theorem count_32_10 : count 32 10 = 5013 := by
  have h := count_rec 32 9 (by decide)
  rw [count_32_9, count_22_10] at h
  exact h

private theorem count_32_11 : count 32 11 = 5708 := by
  have h := count_rec 32 10 (by decide)
  rw [count_32_10, count_21_11] at h
  exact h

private theorem count_32_12 : count 32 12 = 6290 := by
  have h := count_rec 32 11 (by decide)
  rw [count_32_11, count_20_12] at h
  exact h

private theorem count_32_13 : count 32 13 = 6761 := by
  have h := count_rec 32 12 (by decide)
  rw [count_32_12, count_19_13] at h
  exact h

private theorem count_32_14 : count 32 14 = 7139 := by
  have h := count_rec 32 13 (by decide)
  rw [count_32_13, count_18_14] at h
  exact h

private theorem count_32_15 : count 32 15 = 7434 := by
  have h := count_rec 32 14 (by decide)
  rw [count_32_14, count_17_15] at h
  exact h

private theorem count_32_16 : count 32 16 = 7665 := by
  have h := count_rec 32 15 (by decide)
  rw [count_32_15, count_16_16] at h
  exact h

private theorem count_32_17 : count 32 17 = 7841 := by
  have h := count_rec 32 16 (by decide)
  rw [count_32_16, ((count_above 15 17 (by decide)).trans count_15_15)] at h
  exact h

private theorem count_32_18 : count 32 18 = 7976 := by
  have h := count_rec 32 17 (by decide)
  rw [count_32_17, ((count_above 14 18 (by decide)).trans count_14_14)] at h
  exact h

private theorem count_32_19 : count 32 19 = 8077 := by
  have h := count_rec 32 18 (by decide)
  rw [count_32_18, ((count_above 13 19 (by decide)).trans count_13_13)] at h
  exact h

private theorem count_32_20 : count 32 20 = 8154 := by
  have h := count_rec 32 19 (by decide)
  rw [count_32_19, ((count_above 12 20 (by decide)).trans count_12_12)] at h
  exact h

private theorem count_32_21 : count 32 21 = 8210 := by
  have h := count_rec 32 20 (by decide)
  rw [count_32_20, ((count_above 11 21 (by decide)).trans count_11_11)] at h
  exact h

private theorem count_32_22 : count 32 22 = 8252 := by
  have h := count_rec 32 21 (by decide)
  rw [count_32_21, ((count_above 10 22 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_32_23 : count 32 23 = 8282 := by
  have h := count_rec 32 22 (by decide)
  rw [count_32_22, ((count_above 9 23 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_32_24 : count 32 24 = 8304 := by
  have h := count_rec 32 23 (by decide)
  rw [count_32_23, ((count_above 8 24 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_32_25 : count 32 25 = 8319 := by
  have h := count_rec 32 24 (by decide)
  rw [count_32_24, ((count_above 7 25 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_32_26 : count 32 26 = 8330 := by
  have h := count_rec 32 25 (by decide)
  rw [count_32_25, ((count_above 6 26 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_32_27 : count 32 27 = 8337 := by
  have h := count_rec 32 26 (by decide)
  rw [count_32_26, ((count_above 5 27 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_32_28 : count 32 28 = 8342 := by
  have h := count_rec 32 27 (by decide)
  rw [count_32_27, ((count_above 4 28 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_32_29 : count 32 29 = 8345 := by
  have h := count_rec 32 28 (by decide)
  rw [count_32_28, ((count_above 3 29 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_32_30 : count 32 30 = 8347 := by
  have h := count_rec 32 29 (by decide)
  rw [count_32_29, ((count_above 2 30 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_32_31 : count 32 31 = 8348 := by
  have h := count_rec 32 30 (by decide)
  rw [count_32_30, ((count_above 1 31 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_32_32 : count 32 32 = 8349 := by
  have h := count_rec 32 31 (by decide)
  rw [count_32_31, ((count_above 0 32 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_33_0 : count 33 0 = 0 := by exact count_bound_zero 33 (by decide)

private theorem count_33_1 : count 33 1 = 1 := by
  have h := count_rec 33 0 (by decide)
  rw [count_33_0, count_32_1] at h
  exact h

private theorem count_33_2 : count 33 2 = 17 := by
  have h := count_rec 33 1 (by decide)
  rw [count_33_1, count_31_2] at h
  exact h

private theorem count_33_3 : count 33 3 = 108 := by
  have h := count_rec 33 2 (by decide)
  rw [count_33_2, count_30_3] at h
  exact h

private theorem count_33_4 : count 33 4 = 378 := by
  have h := count_rec 33 3 (by decide)
  rw [count_33_3, count_29_4] at h
  exact h

private theorem count_33_5 : count 33 5 = 918 := by
  have h := count_rec 33 4 (by decide)
  rw [count_33_4, count_28_5] at h
  exact h

private theorem count_33_6 : count 33 6 = 1729 := by
  have h := count_rec 33 5 (by decide)
  rw [count_33_5, count_27_6] at h
  exact h

private theorem count_33_7 : count 33 7 = 2738 := by
  have h := count_rec 33 6 (by decide)
  rw [count_33_6, count_26_7] at h
  exact h

private theorem count_33_8 : count 33 8 = 3828 := by
  have h := count_rec 33 7 (by decide)
  rw [count_33_7, count_25_8] at h
  exact h

private theorem count_33_9 : count 33 9 = 4904 := by
  have h := count_rec 33 8 (by decide)
  rw [count_33_8, count_24_9] at h
  exact h

private theorem count_33_10 : count 33 10 = 5888 := by
  have h := count_rec 33 9 (by decide)
  rw [count_33_9, count_23_10] at h
  exact h

private theorem count_33_11 : count 33 11 = 6751 := by
  have h := count_rec 33 10 (by decide)
  rw [count_33_10, count_22_11] at h
  exact h

private theorem count_33_12 : count 33 12 = 7476 := by
  have h := count_rec 33 11 (by decide)
  rw [count_33_11, count_21_12] at h
  exact h

private theorem count_33_13 : count 33 13 = 8073 := by
  have h := count_rec 33 12 (by decide)
  rw [count_33_12, count_20_13] at h
  exact h

private theorem count_33_14 : count 33 14 = 8551 := by
  have h := count_rec 33 13 (by decide)
  rw [count_33_13, count_19_14] at h
  exact h

private theorem count_33_15 : count 33 15 = 8932 := by
  have h := count_rec 33 14 (by decide)
  rw [count_33_14, count_18_15] at h
  exact h

private theorem count_33_16 : count 33 16 = 9228 := by
  have h := count_rec 33 15 (by decide)
  rw [count_33_15, count_17_16] at h
  exact h

private theorem count_33_17 : count 33 17 = 9459 := by
  have h := count_rec 33 16 (by decide)
  rw [count_33_16, ((count_above 16 17 (by decide)).trans count_16_16)] at h
  exact h

private theorem count_33_18 : count 33 18 = 9635 := by
  have h := count_rec 33 17 (by decide)
  rw [count_33_17, ((count_above 15 18 (by decide)).trans count_15_15)] at h
  exact h

private theorem count_33_19 : count 33 19 = 9770 := by
  have h := count_rec 33 18 (by decide)
  rw [count_33_18, ((count_above 14 19 (by decide)).trans count_14_14)] at h
  exact h

private theorem count_33_20 : count 33 20 = 9871 := by
  have h := count_rec 33 19 (by decide)
  rw [count_33_19, ((count_above 13 20 (by decide)).trans count_13_13)] at h
  exact h

private theorem count_33_21 : count 33 21 = 9948 := by
  have h := count_rec 33 20 (by decide)
  rw [count_33_20, ((count_above 12 21 (by decide)).trans count_12_12)] at h
  exact h

private theorem count_33_22 : count 33 22 = 10004 := by
  have h := count_rec 33 21 (by decide)
  rw [count_33_21, ((count_above 11 22 (by decide)).trans count_11_11)] at h
  exact h

private theorem count_33_23 : count 33 23 = 10046 := by
  have h := count_rec 33 22 (by decide)
  rw [count_33_22, ((count_above 10 23 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_33_24 : count 33 24 = 10076 := by
  have h := count_rec 33 23 (by decide)
  rw [count_33_23, ((count_above 9 24 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_33_25 : count 33 25 = 10098 := by
  have h := count_rec 33 24 (by decide)
  rw [count_33_24, ((count_above 8 25 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_33_26 : count 33 26 = 10113 := by
  have h := count_rec 33 25 (by decide)
  rw [count_33_25, ((count_above 7 26 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_33_27 : count 33 27 = 10124 := by
  have h := count_rec 33 26 (by decide)
  rw [count_33_26, ((count_above 6 27 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_33_28 : count 33 28 = 10131 := by
  have h := count_rec 33 27 (by decide)
  rw [count_33_27, ((count_above 5 28 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_33_29 : count 33 29 = 10136 := by
  have h := count_rec 33 28 (by decide)
  rw [count_33_28, ((count_above 4 29 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_33_30 : count 33 30 = 10139 := by
  have h := count_rec 33 29 (by decide)
  rw [count_33_29, ((count_above 3 30 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_33_31 : count 33 31 = 10141 := by
  have h := count_rec 33 30 (by decide)
  rw [count_33_30, ((count_above 2 31 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_33_32 : count 33 32 = 10142 := by
  have h := count_rec 33 31 (by decide)
  rw [count_33_31, ((count_above 1 32 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_33_33 : count 33 33 = 10143 := by
  have h := count_rec 33 32 (by decide)
  rw [count_33_32, ((count_above 0 33 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_34_0 : count 34 0 = 0 := by exact count_bound_zero 34 (by decide)

private theorem count_34_1 : count 34 1 = 1 := by
  have h := count_rec 34 0 (by decide)
  rw [count_34_0, count_33_1] at h
  exact h

private theorem count_34_2 : count 34 2 = 18 := by
  have h := count_rec 34 1 (by decide)
  rw [count_34_1, count_32_2] at h
  exact h

private theorem count_34_3 : count 34 3 = 114 := by
  have h := count_rec 34 2 (by decide)
  rw [count_34_2, count_31_3] at h
  exact h

private theorem count_34_4 : count 34 4 = 411 := by
  have h := count_rec 34 3 (by decide)
  rw [count_34_3, count_30_4] at h
  exact h

private theorem count_34_5 : count 34 5 = 1014 := by
  have h := count_rec 34 4 (by decide)
  rw [count_34_4, count_29_5] at h
  exact h

private theorem count_34_6 : count 34 6 = 1945 := by
  have h := count_rec 34 5 (by decide)
  rw [count_34_5, count_28_6] at h
  exact h

private theorem count_34_7 : count 34 7 = 3120 := by
  have h := count_rec 34 6 (by decide)
  rw [count_34_6, count_27_7] at h
  exact h

private theorem count_34_8 : count 34 8 = 4417 := by
  have h := count_rec 34 7 (by decide)
  rw [count_34_7, count_26_8] at h
  exact h

private theorem count_34_9 : count 34 9 = 5708 := by
  have h := count_rec 34 8 (by decide)
  rw [count_34_8, count_25_9] at h
  exact h

private theorem count_34_10 : count 34 10 = 6912 := by
  have h := count_rec 34 9 (by decide)
  rw [count_34_9, count_24_10] at h
  exact h

private theorem count_34_11 : count 34 11 = 7972 := by
  have h := count_rec 34 10 (by decide)
  rw [count_34_10, count_23_11] at h
  exact h

private theorem count_34_12 : count 34 12 = 8877 := by
  have h := count_rec 34 11 (by decide)
  rw [count_34_11, count_22_12] at h
  exact h

private theorem count_34_13 : count 34 13 = 9624 := by
  have h := count_rec 34 12 (by decide)
  rw [count_34_12, count_21_13] at h
  exact h

private theorem count_34_14 : count 34 14 = 10232 := by
  have h := count_rec 34 13 (by decide)
  rw [count_34_13, count_20_14] at h
  exact h

private theorem count_34_15 : count 34 15 = 10715 := by
  have h := count_rec 34 14 (by decide)
  rw [count_34_14, count_19_15] at h
  exact h

private theorem count_34_16 : count 34 16 = 11098 := by
  have h := count_rec 34 15 (by decide)
  rw [count_34_15, count_18_16] at h
  exact h

private theorem count_34_17 : count 34 17 = 11395 := by
  have h := count_rec 34 16 (by decide)
  rw [count_34_16, count_17_17] at h
  exact h

private theorem count_34_18 : count 34 18 = 11626 := by
  have h := count_rec 34 17 (by decide)
  rw [count_34_17, ((count_above 16 18 (by decide)).trans count_16_16)] at h
  exact h

private theorem count_34_19 : count 34 19 = 11802 := by
  have h := count_rec 34 18 (by decide)
  rw [count_34_18, ((count_above 15 19 (by decide)).trans count_15_15)] at h
  exact h

private theorem count_34_20 : count 34 20 = 11937 := by
  have h := count_rec 34 19 (by decide)
  rw [count_34_19, ((count_above 14 20 (by decide)).trans count_14_14)] at h
  exact h

private theorem count_34_21 : count 34 21 = 12038 := by
  have h := count_rec 34 20 (by decide)
  rw [count_34_20, ((count_above 13 21 (by decide)).trans count_13_13)] at h
  exact h

private theorem count_34_22 : count 34 22 = 12115 := by
  have h := count_rec 34 21 (by decide)
  rw [count_34_21, ((count_above 12 22 (by decide)).trans count_12_12)] at h
  exact h

private theorem count_34_23 : count 34 23 = 12171 := by
  have h := count_rec 34 22 (by decide)
  rw [count_34_22, ((count_above 11 23 (by decide)).trans count_11_11)] at h
  exact h

private theorem count_34_24 : count 34 24 = 12213 := by
  have h := count_rec 34 23 (by decide)
  rw [count_34_23, ((count_above 10 24 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_34_25 : count 34 25 = 12243 := by
  have h := count_rec 34 24 (by decide)
  rw [count_34_24, ((count_above 9 25 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_34_26 : count 34 26 = 12265 := by
  have h := count_rec 34 25 (by decide)
  rw [count_34_25, ((count_above 8 26 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_34_27 : count 34 27 = 12280 := by
  have h := count_rec 34 26 (by decide)
  rw [count_34_26, ((count_above 7 27 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_34_28 : count 34 28 = 12291 := by
  have h := count_rec 34 27 (by decide)
  rw [count_34_27, ((count_above 6 28 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_34_29 : count 34 29 = 12298 := by
  have h := count_rec 34 28 (by decide)
  rw [count_34_28, ((count_above 5 29 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_34_30 : count 34 30 = 12303 := by
  have h := count_rec 34 29 (by decide)
  rw [count_34_29, ((count_above 4 30 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_34_31 : count 34 31 = 12306 := by
  have h := count_rec 34 30 (by decide)
  rw [count_34_30, ((count_above 3 31 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_34_32 : count 34 32 = 12308 := by
  have h := count_rec 34 31 (by decide)
  rw [count_34_31, ((count_above 2 32 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_34_33 : count 34 33 = 12309 := by
  have h := count_rec 34 32 (by decide)
  rw [count_34_32, ((count_above 1 33 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_34_34 : count 34 34 = 12310 := by
  have h := count_rec 34 33 (by decide)
  rw [count_34_33, ((count_above 0 34 (by decide)).trans count_0_0)] at h
  exact h

private theorem count_35_0 : count 35 0 = 0 := by exact count_bound_zero 35 (by decide)

private theorem count_35_1 : count 35 1 = 1 := by
  have h := count_rec 35 0 (by decide)
  rw [count_35_0, count_34_1] at h
  exact h

private theorem count_35_2 : count 35 2 = 18 := by
  have h := count_rec 35 1 (by decide)
  rw [count_35_1, count_33_2] at h
  exact h

private theorem count_35_3 : count 35 3 = 120 := by
  have h := count_rec 35 2 (by decide)
  rw [count_35_2, count_32_3] at h
  exact h

private theorem count_35_4 : count 35 4 = 441 := by
  have h := count_rec 35 3 (by decide)
  rw [count_35_3, count_31_4] at h
  exact h

private theorem count_35_5 : count 35 5 = 1115 := by
  have h := count_rec 35 4 (by decide)
  rw [count_35_4, count_30_5] at h
  exact h

private theorem count_35_6 : count 35 6 = 2172 := by
  have h := count_rec 35 5 (by decide)
  rw [count_35_5, count_29_6] at h
  exact h

private theorem count_35_7 : count 35 7 = 3539 := by
  have h := count_rec 35 6 (by decide)
  rw [count_35_6, count_28_7] at h
  exact h

private theorem count_35_8 : count 35 8 = 5066 := by
  have h := count_rec 35 7 (by decide)
  rw [count_35_7, count_27_8] at h
  exact h

private theorem count_35_9 : count 35 9 = 6615 := by
  have h := count_rec 35 8 (by decide)
  rw [count_35_8, count_26_9] at h
  exact h

private theorem count_35_10 : count 35 10 = 8070 := by
  have h := count_rec 35 9 (by decide)
  rw [count_35_9, count_25_10] at h
  exact h

private theorem count_35_11 : count 35 11 = 9373 := by
  have h := count_rec 35 10 (by decide)
  rw [count_35_10, count_24_11] at h
  exact h

private theorem count_35_12 : count 35 12 = 10489 := by
  have h := count_rec 35 11 (by decide)
  rw [count_35_11, count_23_12] at h
  exact h

private theorem count_35_13 : count 35 13 = 11424 := by
  have h := count_rec 35 12 (by decide)
  rw [count_35_12, count_22_13] at h
  exact h

private theorem count_35_14 : count 35 14 = 12186 := by
  have h := count_rec 35 13 (by decide)
  rw [count_35_13, count_21_14] at h
  exact h

private theorem count_35_15 : count 35 15 = 12801 := by
  have h := count_rec 35 14 (by decide)
  rw [count_35_14, count_20_15] at h
  exact h

private theorem count_35_16 : count 35 16 = 13287 := by
  have h := count_rec 35 15 (by decide)
  rw [count_35_15, count_19_16] at h
  exact h

private theorem count_35_17 : count 35 17 = 13671 := by
  have h := count_rec 35 16 (by decide)
  rw [count_35_16, count_18_17] at h
  exact h

private theorem count_35_18 : count 35 18 = 13968 := by
  have h := count_rec 35 17 (by decide)
  rw [count_35_17, ((count_above 17 18 (by decide)).trans count_17_17)] at h
  exact h

private theorem count_35_19 : count 35 19 = 14199 := by
  have h := count_rec 35 18 (by decide)
  rw [count_35_18, ((count_above 16 19 (by decide)).trans count_16_16)] at h
  exact h

private theorem count_35_20 : count 35 20 = 14375 := by
  have h := count_rec 35 19 (by decide)
  rw [count_35_19, ((count_above 15 20 (by decide)).trans count_15_15)] at h
  exact h

private theorem count_35_21 : count 35 21 = 14510 := by
  have h := count_rec 35 20 (by decide)
  rw [count_35_20, ((count_above 14 21 (by decide)).trans count_14_14)] at h
  exact h

private theorem count_35_22 : count 35 22 = 14611 := by
  have h := count_rec 35 21 (by decide)
  rw [count_35_21, ((count_above 13 22 (by decide)).trans count_13_13)] at h
  exact h

private theorem count_35_23 : count 35 23 = 14688 := by
  have h := count_rec 35 22 (by decide)
  rw [count_35_22, ((count_above 12 23 (by decide)).trans count_12_12)] at h
  exact h

private theorem count_35_24 : count 35 24 = 14744 := by
  have h := count_rec 35 23 (by decide)
  rw [count_35_23, ((count_above 11 24 (by decide)).trans count_11_11)] at h
  exact h

private theorem count_35_25 : count 35 25 = 14786 := by
  have h := count_rec 35 24 (by decide)
  rw [count_35_24, ((count_above 10 25 (by decide)).trans count_10_10)] at h
  exact h

private theorem count_35_26 : count 35 26 = 14816 := by
  have h := count_rec 35 25 (by decide)
  rw [count_35_25, ((count_above 9 26 (by decide)).trans count_9_9)] at h
  exact h

private theorem count_35_27 : count 35 27 = 14838 := by
  have h := count_rec 35 26 (by decide)
  rw [count_35_26, ((count_above 8 27 (by decide)).trans count_8_8)] at h
  exact h

private theorem count_35_28 : count 35 28 = 14853 := by
  have h := count_rec 35 27 (by decide)
  rw [count_35_27, ((count_above 7 28 (by decide)).trans count_7_7)] at h
  exact h

private theorem count_35_29 : count 35 29 = 14864 := by
  have h := count_rec 35 28 (by decide)
  rw [count_35_28, ((count_above 6 29 (by decide)).trans count_6_6)] at h
  exact h

private theorem count_35_30 : count 35 30 = 14871 := by
  have h := count_rec 35 29 (by decide)
  rw [count_35_29, ((count_above 5 30 (by decide)).trans count_5_5)] at h
  exact h

private theorem count_35_31 : count 35 31 = 14876 := by
  have h := count_rec 35 30 (by decide)
  rw [count_35_30, ((count_above 4 31 (by decide)).trans count_4_4)] at h
  exact h

private theorem count_35_32 : count 35 32 = 14879 := by
  have h := count_rec 35 31 (by decide)
  rw [count_35_31, ((count_above 3 32 (by decide)).trans count_3_3)] at h
  exact h

private theorem count_35_33 : count 35 33 = 14881 := by
  have h := count_rec 35 32 (by decide)
  rw [count_35_32, ((count_above 2 33 (by decide)).trans count_2_2)] at h
  exact h

private theorem count_35_34 : count 35 34 = 14882 := by
  have h := count_rec 35 33 (by decide)
  rw [count_35_33, ((count_above 1 34 (by decide)).trans count_1_1)] at h
  exact h

private theorem count_35_35 : count 35 35 = 14883 := by
  have h := count_rec 35 34 (by decide)
  rw [count_35_34, ((count_above 0 35 (by decide)).trans count_0_0)] at h
  exact h

theorem pair_count :
    (∑ n ∈ Finset.Icc (2 : Nat) 35,
      Nat.choose (Fintype.card (Nat.Partition n)) 2) = (341967682 : Nat) := by
  simp_rw [card_eq_count]
  norm_num [Nat.choose_two_right, Finset.sum_Icc_succ_top, count_2_2, count_3_3, count_4_4, count_5_5, count_6_6, count_7_7, count_8_8, count_9_9, count_10_10, count_11_11, count_12_12, count_13_13, count_14_14, count_15_15, count_16_16, count_17_17, count_18_18, count_19_19, count_20_20, count_21_21, count_22_22, count_23_23, count_24_24, count_25_25, count_26_26, count_27_27, count_28_28, count_29_29, count_30_30, count_31_31, count_32_32, count_33_33, count_34_34, count_35_35]

end KempCount


namespace KempArithmetic

-- Replayed from the same pinned TauCeti Diagram module (Apache-2.0).
theorem rowLen_injective : Function.Injective YoungDiagram.rowLen := by
  intro μ ν h
  ext c
  obtain ⟨i, j⟩ := c
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, congrFun h i]

-- Elementary connections to Mathlib's existing YoungDiagram definitions.
-- The row-zero argument agrees with TauCeti.Combinatorics.Young.Diagram,
-- b2350004c40546f72a9ed4f47921b94b9517174e, Apache-2.0; locally replayed here.
theorem rowLen_eq_zero_of_colLen_le {μ : YoungDiagram} {i : Nat} (hi : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  by_contra h
  exact absurd (YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h))) (Nat.not_lt.mpr hi)

private theorem sum_list_range (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem card_eq_sum_range_rowLen (μ : YoungDiagram) {N : Nat} (hN : μ.colLen 0 ≤ N) :
    μ.card = ∑ i ∈ Finset.range N, μ.rowLen i := by
  have hz : (∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i) =
      ∑ i ∈ Finset.range N, μ.rowLen i := by
    apply Finset.sum_subset (Finset.range_mono hN)
    intro i hi hnot
    exact rowLen_eq_zero_of_colLen_le (Nat.le_of_not_gt
      (fun h => hnot (Finset.mem_range.mpr h)))
  rw [← hz, ← sum_list_range]
  exact μ.sum_rowLens_eq_card.symm

theorem partition_injective {n : Nat} : Function.Injective (YoungDiagram.ofPartition (n := n)) :=
  fun _ _ h => YoungDiagram.equivPartition.symm.injective (Subtype.ext h)


def shifted (μ : YoungDiagram) (d : Nat) (i : Fin d) : Real :=
  (μ.rowLen i.val : Real) - ((i.val + 1 : Nat) : Real)

theorem shifted_antitone (μ : YoungDiagram) (d : Nat) : Antitone (shifted μ d) := by
  intro i j hij
  have hrow : (μ.rowLen j.val : Real) ≤ (μ.rowLen i.val : Real) := by
    exact_mod_cast μ.rowLen_anti i.val j.val hij
  have hidx : (i.val : Real) ≤ (j.val : Real) := by exact_mod_cast hij
  simp only [shifted, Nat.cast_add, Nat.cast_one]
  linarith

theorem sum_rows (μ : YoungDiagram) (d : Nat) (hd : μ.colLen 0 ≤ d) :
    (∑ i : Fin d, (μ.rowLen i.val : Real)) = (μ.card : Real) := by
  have hnat : (∑ i : Fin d, μ.rowLen i.val) = μ.card := by
    rw [Fin.sum_univ_eq_sum_range]
    exact (KempArithmetic.card_eq_sum_range_rowLen μ hd).symm
  exact_mod_cast hnat

theorem shifted_sum_eq (μ ν : YoungDiagram) (d : Nat)
    (hμ : μ.colLen 0 ≤ d) (hν : ν.colLen 0 ≤ d) (hcard : μ.card = ν.card) :
    (∑ i : Fin d, shifted μ d i) = ∑ i : Fin d, shifted ν d i := by
  simp only [shifted, Finset.sum_sub_distrib, sum_rows μ d hμ, sum_rows ν d hν, hcard]

theorem shifted_injective (μ ν : YoungDiagram) (d : Nat)
    (hμ : μ.colLen 0 ≤ d) (hν : ν.colLen 0 ≤ d)
    (he : shifted μ d = shifted ν d) : μ = ν := by
  apply KempArithmetic.rowLen_injective
  funext i
  by_cases hi : i < d
  · have hs := congrFun he (⟨i, hi⟩ : Fin d)
    simp only [shifted] at hs
    exact_mod_cast (sub_left_inj.mp hs)
  · rw [KempArithmetic.rowLen_eq_zero_of_colLen_le (hμ.trans (Nat.le_of_not_gt hi)),
      KempArithmetic.rowLen_eq_zero_of_colLen_le (hν.trans (Nat.le_of_not_gt hi))]

theorem two_le_length {d : Nat} (a b : Fin d → Real)
    (hab : a ≠ b) (hsum : (∑ i : Fin d, a i) = ∑ i : Fin d, b i) : 2 ≤ d := by
  by_contra hd
  have he : d = 0 ∨ d = 1 := by omega
  rcases he with rfl | rfl
  · exact hab (Subsingleton.elim a b)
  · apply hab
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa using hsum

theorem signVariations_length_bound (l : List Real) :
    l.signVariations ≤ l.length - 1 := by
  unfold List.signVariations
  apply Nat.sub_le_sub_right
  exact (List.destutter_sublist _ _).length_le.trans
    (List.filter_sublist.length_le.trans (by simp))

theorem signVariations_append_zero (l : List Real) :
    (l ++ [0]).signVariations = l.signVariations := by
  simp [List.signVariations]

theorem signVariations_endpoints {d : Nat} (f : Fin (d + 1) → Real) (hd : 2 ≤ d)
    (hzero : f 0 = 0) (hlast : f (Fin.last d) = 0) :
    (List.ofFn f).signVariations + 2 ≤ d := by
  cases d with
  | zero => omega
  | succ d =>
    rw [List.ofFn_succ_last, hlast, signVariations_append_zero, List.ofFn_succ]
    simp only [Fin.castSucc_zero, hzero, List.signVariations_zero_cons]
    have h := signVariations_length_bound (List.ofFn (fun i : Fin d => f i.succ.castSucc))
    rw [List.length_ofFn] at h
    omega

theorem rows_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)


end KempArithmetic

-- Conditional only on the exact native real-list MomentSeparation supplier.
-- The pair-count conjunct and all reduction support are locally proved.
theorem checked_arithmetic_connection
 (MomentSeparation : (
∀ (d : Nat) (a b : Fin d → Real),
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
  ∃ m : Nat, 2 ≤ m ∧ m ≤ s + 2 ∧ P a m ≠ P b m
)) :
((Finset.sum (Finset.Icc (2 : Nat) 35)
    (fun n : Nat => Nat.choose (Fintype.card (Nat.Partition n)) 2) =
  (341967682 : Nat)) ∧
∀ (n : Nat), 2 ≤ n → n ≤ 35 →
  ∀ (lam mu : Nat.Partition n), lam ≠ mu →
    let d : Nat := Nat.max
      (YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0)
      (YoungDiagram.colLen (YoungDiagram.ofPartition mu) 0)
    let a : Fin d → Int := fun i =>
      (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Int) -
        ((Fin.val i + 1 : Nat) : Int)
    let b : Fin d → Int := fun i =>
      (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Int) -
        ((Fin.val i + 1 : Nat) : Int)
    let D : Fin (d + 1) → Int := fun j =>
      Finset.sum
        (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
          (Finset.univ : Finset (Fin d)))
        (fun i => a i - b i)
    let s : Nat := List.signVariations (List.ofFn D)
    let P : (Fin d → Int) → Nat → Int := fun v r =>
      Finset.sum (Finset.univ : Finset (Fin d)) (fun i => v i ^ r)
    ∃ m : Nat, 2 ≤ m ∧ m ≤ s + 2 ∧ P a m ≠ P b m) := by
  constructor
  · exact KempCount.pair_count
  · intro n hn2 hn35 lam mu hne d a b D s P
    have hrowsL : (YoungDiagram.ofPartition lam).colLen 0 ≤ d := le_max_left _ _
    have hrowsM : (YoungDiagram.ofPartition mu).colLen 0 ≤ d := le_max_right _ _
    let ar : Fin d → Real := fun i => (a i : Real)
    let br : Fin d → Real := fun i => (b i : Real)
    have har : ar = KempArithmetic.shifted (YoungDiagram.ofPartition lam) d := by
      funext i
      simp [ar, a, KempArithmetic.shifted]
    have hbr : br = KempArithmetic.shifted (YoungDiagram.ofPartition mu) d := by
      funext i
      simp [br, b, KempArithmetic.shifted]
    have ha : Antitone ar := by rw [har]; exact KempArithmetic.shifted_antitone _ _
    have hb : Antitone br := by rw [hbr]; exact KempArithmetic.shifted_antitone _ _
    have hab : ar ≠ br := by
      intro heq
      rw [har, hbr] at heq
      exact hne (KempArithmetic.partition_injective
        (KempArithmetic.shifted_injective _ _ d hrowsL hrowsM heq))
    have hsum : (∑ i : Fin d, ar i) = ∑ i : Fin d, br i := by
      rw [har, hbr]
      exact KempArithmetic.shifted_sum_eq _ _ d hrowsL hrowsM (by simp)
    have hl : List.ofFn (fun j : Fin (d + 1) =>
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), ar i) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), br i)) =
        (List.ofFn D).map (fun x : Int => (x : Real)) := by
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext j
      simp [ar, br, D, Finset.sum_sub_distrib]
    have hsc : (List.ofFn (fun j : Fin (d + 1) =>
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), ar i) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), br i))).signVariations = s := by
      rw [hl]
      exact List.signVariations_map (fun x : Int => sign_intCast x) (List.ofFn D)
    obtain ⟨m, hm2, hms, hmne⟩ := MomentSeparation d ar br ha hb hab hsum
    rw [hsc] at hms
    refine ⟨m, hm2, hms, ?_⟩
    intro heq
    apply hmne
    have hc := congrArg (fun x : Int => (x : Real)) heq
    simpa only [P, ar, br, Int.cast_sum, Int.cast_pow] using hc

#print axioms checked_arithmetic_connection
