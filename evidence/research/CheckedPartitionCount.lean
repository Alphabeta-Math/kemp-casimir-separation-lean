import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic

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

#print axioms count_rec
#print axioms count_zero
#print axioms card_eq_pc

end KempCount
