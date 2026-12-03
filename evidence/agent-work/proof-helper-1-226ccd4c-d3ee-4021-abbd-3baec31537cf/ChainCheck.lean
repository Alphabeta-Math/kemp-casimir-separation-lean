import Proofs.VariationContraction
import Proofs.PrefixEnvelopeIdentity
import Proofs.ContinuousNonnegativeZeroIntegral
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.Nat.Find
import Mathlib.Tactic
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Basic.Sign.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Topology.Algebra.Polynomial

set_option maxHeartbeats 2000000

open SignType

namespace KempSeparator

def Witness (H : Real → Real) (c : Nat) : Prop :=
  ∃ t : Fin (c + 1) → Real, StrictMono t ∧ (∀ i, H (t i) ≠ 0) ∧
    ∀ i : Fin c, sign (H (t i.castSucc)) ≠ sign (H (t i.succ))

theorem witness_variations {H : Real → Real} {c : Nat}
    (t : Fin (c + 1) → Real) (hn : ∀ i, H (t i) ≠ 0)
    (ha : ∀ i : Fin c, sign (H (t i.castSucc)) ≠ sign (H (t i.succ))) :
    (List.ofFn (fun i => H (t i))).signVariations = c := by
  rw [KempVariation.signVariations_of_sign_chain]
  · simp
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hn i
  · rw [List.map_ofFn]
    apply List.isChain_ofFn.mpr
    intro i hi
    exact ha ⟨i, by omega⟩

theorem maximal_samples {H : Real → Real} {s : Nat}
    (hn : ∃ t : Real, H t ≠ 0)
    (hb : ∀ samples : List Real, samples.Pairwise (· < ·) →
      (samples.map H).signVariations ≤ s) :
    ∃ c : Nat, c ≤ s ∧ Witness H c ∧ ∀ m : Nat, Witness H m → m ≤ c := by
  classical
  have hzero : Witness H 0 := by
    obtain ⟨x, hx⟩ := hn
    refine ⟨fun _ => x, ?_, fun _ => hx, ?_⟩
    · intro i j hij
      have he : i = j := Fin.ext (by omega)
      subst j
      exact False.elim ((lt_irrefl i) hij)
    · intro i
      exact Fin.elim0 i
  have hbounded (c : Nat) (hc : Witness H c) : c ≤ s := by
    obtain ⟨t, ht, hn, ha⟩ := hc
    have h := hb (List.ofFn t) (List.pairwise_ofFn.mpr (fun _ _ hij => ht hij))
    simp only [List.map_ofFn, Function.comp_def] at h
    rw [witness_variations t hn ha] at h
    exact h
  refine ⟨Nat.findGreatest (Witness H) s, Nat.findGreatest_le s, ?_, ?_⟩
  · exact Nat.findGreatest_spec (Nat.zero_le s) hzero
  · intro m hm
    exact Nat.le_findGreatest (hbounded m hm) hm

theorem witness_of_list {H : Real → Real} (l : List Real) (c : Nat)
    (hlen : l.length = c + 1) (hs : l.Pairwise (· < ·))
    (hn : ∀ x ∈ l, H x ≠ 0)
    (hc : l.IsChain (fun x y => sign (H x) ≠ sign (H y))) : Witness H c := by
  let t : Fin (c + 1) → Real := fun i => l[i.val]'(by omega)
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i j hij
    exact List.pairwise_iff_getElem.mp hs i.val j.val (by omega) (by omega) hij
  · intro i
    exact hn _ (List.getElem_mem (by omega))
  · intro i
    exact List.isChain_iff_getElem.mp hc i.val (by omega)

theorem chain_insert_pair {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} {a b x y : α}
    (hc : (l₁ ++ a :: b :: l₂).IsChain R)
    (hax : R a x) (hxy : R x y) (hyb : R y b) :
    (l₁ ++ a :: x :: y :: b :: l₂).IsChain R := by
  obtain ⟨hp, _, ht⟩ := List.isChain_append_cons_cons.mp hc
  apply List.isChain_append_cons_cons.mpr
  exact ⟨hp, hax, .cons_cons hxy (.cons_cons hyb ht)⟩

theorem witness_insert_pair {H : Real → Real} (l₁ l₂ : List Real) (a b x y : Real) (c : Nat)
    (hlen : (l₁ ++ a :: b :: l₂).length = c + 1)
    (hs : (l₁ ++ a :: b :: l₂).Pairwise (· < ·))
    (hn : ∀ z ∈ l₁ ++ a :: b :: l₂, H z ≠ 0)
    (hc : (l₁ ++ a :: b :: l₂).IsChain (fun u v => sign (H u) ≠ sign (H v)))
    (hax : a < x) (hxy : x < y) (hyb : y < b)
    (hnx : H x ≠ 0) (hny : H y ≠ 0)
    (hRax : sign (H a) ≠ sign (H x))
    (hRxy : sign (H x) ≠ sign (H y))
    (hRyb : sign (H y) ≠ sign (H b)) : Witness H (c + 2) := by
  apply witness_of_list (l₁ ++ a :: x :: y :: b :: l₂) (c + 2)
  · simp only [List.length_append, List.length_cons] at hlen ⊢
    omega
  · exact (chain_insert_pair hs.isChain hax hxy hyb).pairwise
  · simp only [List.forall_mem_append, List.forall_mem_cons] at hn ⊢
    exact ⟨hn.1, hn.2.1, hnx, hny, hn.2.2.1, hn.2.2.2⟩
  · exact chain_insert_pair hc hRax hRxy hRyb

theorem tuple_chain {H : Real → Real} {c : Nat} (t : Fin (c + 1) → Real)
    (ha : ∀ i : Fin c, sign (H (t i.castSucc)) ≠ sign (H (t i.succ))) :
    (List.ofFn t).IsChain (fun x y => sign (H x) ≠ sign (H y)) := by
  apply List.isChain_ofFn.mpr
  intro i hi
  exact ha ⟨i, by omega⟩

theorem witness_prepend {H : Real → Real} {c : Nat} (t : Fin (c + 1) → Real)
    (ht : StrictMono t) (hn : ∀ i, H (t i) ≠ 0)
    (ha : ∀ i : Fin c, sign (H (t i.castSucc)) ≠ sign (H (t i.succ)))
    (x : Real) (hx : x < t 0) (hnx : H x ≠ 0)
    (hs : sign (H x) ≠ sign (H (t 0))) : Witness H (c + 1) := by
  apply witness_of_list (x :: List.ofFn t) (c + 1)
  · simp
  · apply List.pairwise_cons.mpr
    refine ⟨?_, List.pairwise_ofFn.mpr (fun _ _ h => ht h)⟩
    intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact hx.trans_le (ht.monotone (Fin.zero_le i))
  · simp only [List.forall_mem_cons]
    refine ⟨hnx, ?_⟩
    intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact hn i
  · have hc := tuple_chain t ha
    rw [List.ofFn_succ] at hc ⊢
    exact .cons_cons hs hc

theorem witness_append {H : Real → Real} {c : Nat} (t : Fin (c + 1) → Real)
    (ht : StrictMono t) (hn : ∀ i, H (t i) ≠ 0)
    (ha : ∀ i : Fin c, sign (H (t i.castSucc)) ≠ sign (H (t i.succ)))
    (x : Real) (hx : t (Fin.last c) < x) (hnx : H x ≠ 0)
    (hs : sign (H (t (Fin.last c))) ≠ sign (H x)) : Witness H (c + 1) := by
  have happ {R : Real → Real → Prop} (hc : (List.ofFn t).IsChain R)
      (hedge : R (t (Fin.last c)) x) : (List.ofFn t ++ [x]).IsChain R := by
    rw [List.ofFn_succ_last] at hc ⊢
    simp only [List.append_assoc, List.singleton_append]
    exact List.isChain_append_cons_cons.mpr ⟨hc, hedge, .singleton x⟩
  apply witness_of_list (List.ofFn t ++ [x]) (c + 1)
  · simp
  · exact (happ (List.pairwise_ofFn.mpr (fun _ _ h => ht h)).isChain hx).pairwise
  · simp only [List.forall_mem_append, List.forall_mem_singleton]
    refine ⟨?_, hnx⟩
    intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact hn i
  · exact happ (tuple_chain t ha) hs

theorem maximal_exterior_signs {H : Real → Real} {c : Nat} (t : Fin (c + 1) → Real)
    (ht : StrictMono t) (hn : ∀ i, H (t i) ≠ 0)
    (ha : ∀ i : Fin c, sign (H (t i.castSucc)) ≠ sign (H (t i.succ)))
    (hmax : ∀ m, Witness H m → m ≤ c) :
    (∀ x, x < t 0 → H x ≠ 0 → sign (H x) = sign (H (t 0))) ∧
    (∀ x, t (Fin.last c) < x → H x ≠ 0 → sign (H x) = sign (H (t (Fin.last c)))) := by
  constructor
  · intro x hx hnx
    by_contra hs
    have h := hmax (c + 1) (witness_prepend t ht hn ha x hx hnx hs)
    omega
  · intro x hx hnx
    by_contra hs
    have h := hmax (c + 1) (witness_append t ht hn ha x hx hnx (Ne.symm hs))
    omega

theorem no_backtrack {H : Real → Real} {c : Nat} (t : Fin (c + 1) → Real)
    (ht : StrictMono t) (hn : ∀ i, H (t i) ≠ 0)
    (ha : ∀ i : Fin c, sign (H (t i.castSucc)) ≠ sign (H (t i.succ)))
    (hmax : ∀ m, Witness H m → m ≤ c) (i : Fin c)
    (x y : Real) (hax : t i.castSucc < x) (hxy : x < y) (hyb : y < t i.succ)
    (hnx : H x ≠ 0) (hny : H y ≠ 0)
    (hxs : sign (H x) = sign (H (t i.succ)))
    (hys : sign (H y) = sign (H (t i.castSucc))) : False := by
  let l := List.ofFn t
  have hsplit : l = l.take i.val ++ t i.castSucc :: t i.succ :: l.drop (i.val + 2) := by
    calc
      l = l.take i.val ++ l.drop i.val := (List.take_append_drop _ _).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons (by simp only [l, List.length_ofFn]; omega),
          List.drop_eq_getElem_cons (by simp only [l, List.length_ofFn]; omega)]
        simp only [l, List.getElem_ofFn]
        apply congrArg (fun rest : List Real => l.take i.val ++ rest)
        apply congrArg₂ List.cons
        · exact congrArg t (Fin.ext (by simp))
        · apply congrArg₂ List.cons
          · exact congrArg t (Fin.ext (by simp))
          · exact congrArg (fun n : Nat => l.drop n) (by omega)
  have hsorted : l.Pairwise (· < ·) := List.pairwise_ofFn.mpr (fun _ _ h => ht h)
  have hchain : l.IsChain (fun x y => sign (H x) ≠ sign (H y)) := tuple_chain t ha
  have hnonzero : ∀ z ∈ l, H z ≠ 0 := by
    intro z hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    exact hn j
  have hlen : l.length = c + 1 := List.length_ofFn
  rw [hsplit] at hsorted hchain hnonzero hlen
  have hw := witness_insert_pair (l.take i.val) (l.drop (i.val + 2))
    (t i.castSucc) (t i.succ) x y c hlen hsorted hnonzero hchain hax hxy hyb hnx hny
    (by rw [hxs]; exact ha i)
    (by rw [hxs, hys]; exact (ha i).symm)
    (by rw [hys]; exact ha i)
  have h := hmax (c + 2) hw
  omega


end KempSeparator

namespace KempSeparatorReceipt

-- Exact concrete hinge/prefix connection at the assigned endpoint.
-- All finite filters and the dimension remain symbolic.
theorem native_connection (d : Nat) (a b : Fin d → Real)
    (ha : Antitone a) (hb : Antitone b)
    (hnonzero : ∃ x : Real,
      (∑ i : Fin d, max (a i - x) 0) -
        (∑ i : Fin d, max (b i - x) 0) ≠ 0) :
    let H : Real → Real := fun x =>
      (∑ i : Fin d, max (a i - x) 0) -
        (∑ i : Fin d, max (b i - x) 0)
    let s := List.signVariations (List.ofFn (fun j : Fin (d + 1) =>
      Finset.sum (Finset.filter (fun i : Fin d => i.val < j.val) Finset.univ) a -
      Finset.sum (Finset.filter (fun i : Fin d => i.val < j.val) Finset.univ) b))
    ∃ c : Nat, c ≤ s ∧ KempSeparator.Witness H c ∧
      ∀ m : Nat, KempSeparator.Witness H m → m ≤ c := by
  intro H s
  have hbound : ∀ samples : List Real, samples.Pairwise (· < ·) →
      (samples.map H).signVariations ≤ s := VariationContraction d a b ha hb
  exact KempSeparator.maximal_samples hnonzero hbound

-- The lower extreme is explicit; no positive-c assumption is needed.
theorem zero_bound {H : Real → Real} (hn : ∃ x, H x ≠ 0)
    (hb : ∀ samples : List Real, samples.Pairwise (· < ·) →
      (samples.map H).signVariations ≤ 0) :
    KempSeparator.Witness H 0 ∧
      ∀ m : Nat, KempSeparator.Witness H m → m = 0 := by
  obtain ⟨c, hc, hw, hm⟩ := KempSeparator.maximal_samples hn hb
  have he : c = 0 := Nat.eq_zero_of_le_zero hc
  subst c
  exact ⟨hw, fun m h => Nat.eq_zero_of_le_zero (hm m h)⟩

theorem singleton_count (H : Real → Real) (x : Real) (hx : H x ≠ 0) :
    (List.ofFn (fun _ : Fin (0 + 1) => H x)).signVariations = 0 := by
  exact KempSeparator.witness_variations (fun _ => x) (fun _ => hx)
    (fun i => Fin.elim0 i)

end KempSeparatorReceipt

#check VariationContraction
#check KempVariation.signVariations_of_sign_chain
#print axioms VariationContraction
#print axioms KempVariation.signVariations_of_sign_chain
#print axioms KempSeparator.Witness
#print axioms KempSeparator.witness_variations
#print axioms KempSeparator.maximal_samples
#print axioms KempSeparator.witness_of_list
#print axioms KempSeparator.chain_insert_pair
#print axioms KempSeparator.witness_insert_pair
#print axioms KempSeparator.tuple_chain
#print axioms KempSeparator.witness_prepend
#print axioms KempSeparator.witness_append
#print axioms KempSeparator.maximal_exterior_signs
#print axioms KempSeparator.no_backtrack
#print axioms KempSeparatorReceipt.native_connection
#print axioms KempSeparatorReceipt.zero_bound
#print axioms KempSeparatorReceipt.singleton_count
