import Proofs.VariationContraction
import Proofs.PrefixEnvelopeIdentity
import Proofs.ContinuousNonnegativeZeroIntegral
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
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

theorem nonzero_of_sign_eq {x y : Real} (hy : y ≠ 0) (h : sign x = sign y) : x ≠ 0 := by
  intro hx
  have hzero : sign y = 0 := by rw [← h, hx, sign_zero]
  exact hy (sign_eq_zero_iff.mp hzero)

theorem gap_order {H : Real → Real} {c : Nat} (t : Fin (c + 1) → Real)
    (ht : StrictMono t) (hn : ∀ i, H (t i) ≠ 0)
    (ha : ∀ i : Fin c, sign (H (t i.castSucc)) ≠ sign (H (t i.succ)))
    (hmax : ∀ m, Witness H m → m ≤ c) (i : Fin c) (x y : Real)
    (hx : x ∈ Set.Icc (t i.castSucc) (t i.succ))
    (hy : y ∈ Set.Icc (t i.castSucc) (t i.succ))
    (hxs : sign (H x) = sign (H (t i.castSucc)))
    (hys : sign (H y) = sign (H (t i.succ))) : x < y := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact h
  · exact False.elim ((ha i) (hxs.symm.trans hys))
  · have hay : t i.castSucc < y := by
      apply lt_of_le_of_ne hy.1
      intro heq
      exact (ha i) (by simpa only [← heq] using hys)
    have hxb : x < t i.succ := by
      apply lt_of_le_of_ne hx.2
      intro heq
      exact (ha i) (by simpa only [heq] using hxs.symm)
    exact False.elim (no_backtrack t ht hn ha hmax i y x hay h hxb
      (nonzero_of_sign_eq (hn i.succ) hys) (nonzero_of_sign_eq (hn i.castSucc) hxs) hys hxs)


end KempSeparator




open Set Filter Topology

namespace KempSeparator

/-- An ordered positive-to-negative transition has a separating zero, including zero plateaus. -/
theorem sign_boundary (H : Real → Real) (hH : Continuous H) (a b : Real)
    (hab : a < b) (ha : 0 < H a) (hb : H b < 0)
    (horder : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, 0 < H x → H y < 0 → x < y) :
    ∃ z : Real, a < z ∧ z < b ∧ H z = 0 ∧
      ∀ x ∈ Icc a b, H x ≠ 0 →
        ((0 < H x ↔ x < z) ∧ (H x < 0 ↔ z < x)) := by
  let L : Set Real := {x | x ∈ Icc a b ∧ 0 < H x}
  have haL : a ∈ L := ⟨⟨le_rfl, hab.le⟩, ha⟩
  have hne : L.Nonempty := ⟨a, haL⟩
  have hbd : BddAbove L := ⟨b, fun _ hx => hx.1.2⟩
  let z := sSup L
  have haz : a ≤ z := le_csSup hbd haL
  have hzb : z ≤ b := csSup_le hne (fun _ hx => hx.1.2)
  have hclosed : IsClosed {x : Real | 0 ≤ H x} := isClosed_le continuous_const hH
  have hHz : 0 ≤ H z :=
    (closure_minimal (fun x (hx : x ∈ L) => hx.2.le) hclosed) (csSup_mem_closure hne hbd)
  have hzb' : z < b := by
    by_contra h
    have he : z = b := le_antisymm hzb (le_of_not_gt h)
    rw [he] at hHz
    linarith
  have hz : H z = 0 := by
    apply le_antisymm _ hHz
    by_contra h
    have hpos : 0 < H z := lt_of_not_ge h
    have hopen : IsOpen {x : Real | 0 < H x} := isOpen_lt continuous_const hH
    have hnhds : {x : Real | 0 < H x} ∩ Iio b ∈ 𝓝 z :=
      inter_mem (hopen.mem_nhds hpos) (Iio_mem_nhds hzb')
    obtain ⟨l, r, ⟨hlz, hzr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
    let t := (z + r) / 2
    have hzt : z < t := by dsimp [t]; linarith
    have ht : t ∈ Ioo l r := by dsimp [t]; constructor <;> linarith
    have hmem := hsub ht
    have htL : t ∈ L := ⟨⟨haz.trans hzt.le, hmem.2.le⟩, hmem.1⟩
    have htz : t ≤ z := le_csSup hbd htL
    exact (not_lt_of_ge htz) hzt
  have haz' : a < z := by
    by_contra h
    have he : z = a := le_antisymm (le_of_not_gt h) haz
    rw [he] at hz
    linarith
  refine ⟨z, haz', hzb', hz, ?_⟩
  intro x hx hnx
  have hpos (hp : 0 < H x) : x < z := by
    have hxz : x ≤ z := le_csSup hbd ⟨hx, hp⟩
    by_contra h
    have he : x = z := le_antisymm hxz (le_of_not_gt h)
    rw [he, hz] at hp
    exact (lt_irrefl 0) hp
  have hneg (hn : H x < 0) : z < x := by
    have hzx : z ≤ x := csSup_le hne (fun y hy => (horder y hy.1 x hx hy.2 hn).le)
    by_contra h
    have he : x = z := le_antisymm (le_of_not_gt h) hzx
    rw [he, hz] at hn
    exact (lt_irrefl 0) hn
  constructor
  · refine ⟨hpos, ?_⟩
    intro hxz
    by_contra hp
    have hn : H x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hnx
    have hzx := hneg hn
    linarith
  · refine ⟨hneg, ?_⟩
    intro hzx
    by_contra hn
    have hp : 0 < H x := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hnx)
    have hxz := hpos hp
    linarith


end KempSeparator

namespace KempSeparator

theorem separator_roots {H : Real → Real} {c : Nat} (hH : Continuous H)
    (t : Fin (c + 1) → Real) (ht : StrictMono t) (hn : ∀ i, H (t i) ≠ 0)
    (ha : ∀ i : Fin c, sign (H (t i.castSucc)) ≠ sign (H (t i.succ)))
    (hmax : ∀ m, Witness H m → m ≤ c) :
    ∃ z : Fin c → Real, StrictMono z ∧
      ∀ i : Fin c, t i.castSucc < z i ∧ z i < t i.succ ∧ H (z i) = 0 ∧
        ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ), H x ≠ 0 →
          ((sign (H x) = sign (H (t i.castSucc)) ↔ x < z i) ∧
            (sign (H x) = sign (H (t i.succ)) ↔ z i < x)) := by
  classical
  have hex (i : Fin c) : ∃ z : Real,
      t i.castSucc < z ∧ z < t i.succ ∧ H z = 0 ∧
        ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ), H x ≠ 0 →
          ((sign (H x) = sign (H (t i.castSucc)) ↔ x < z) ∧
            (sign (H x) = sign (H (t i.succ)) ↔ z < x)) := by
    have hab : t i.castSucc < t i.succ := ht i.castSucc_lt_succ
    by_cases hp : 0 < H (t i.castSucc)
    · have hright : H (t i.succ) < 0 := by
        rcases lt_or_gt_of_ne (hn i.succ) with hneg | hpos
        · exact hneg
        · exact False.elim ((ha i) (by rw [sign_pos hp, sign_pos hpos]))
      have hord : ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ),
          ∀ y ∈ Set.Icc (t i.castSucc) (t i.succ), 0 < H x → H y < 0 → x < y := by
        intro x hx y hy hpos hneg
        exact gap_order t ht hn ha hmax i x y hx hy
          ((sign_pos hpos).trans (sign_pos hp).symm)
          ((sign_neg hneg).trans (sign_neg hright).symm)
      obtain ⟨z, haz, hzb, hz, hclass⟩ := sign_boundary H hH _ _ hab hp hright hord
      refine ⟨z, haz, hzb, hz, ?_⟩
      intro x hx hnx
      simpa only [sign_pos hp, sign_neg hright, sign_eq_one_iff, sign_eq_neg_one_iff] using
        hclass x hx hnx
    · have hleft : H (t i.castSucc) < 0 := lt_of_le_of_ne (le_of_not_gt hp) (hn i.castSucc)
      have hright : 0 < H (t i.succ) := by
        rcases lt_or_gt_of_ne (hn i.succ) with hneg | hpos
        · exact False.elim ((ha i) (by rw [sign_neg hleft, sign_neg hneg]))
        · exact hpos
      have hord : ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ),
          ∀ y ∈ Set.Icc (t i.castSucc) (t i.succ), 0 < -H x → -H y < 0 → x < y := by
        intro x hx y hy hpos hneg
        have hxneg : H x < 0 := by linarith
        have hypos : 0 < H y := by linarith
        exact gap_order t ht hn ha hmax i x y hx hy
          ((sign_neg hxneg).trans (sign_neg hleft).symm)
          ((sign_pos hypos).trans (sign_pos hright).symm)
      obtain ⟨z, haz, hzb, hz, hclass⟩ := sign_boundary (fun x => -H x) hH.neg _ _ hab
        (by linarith) (by linarith) hord
      refine ⟨z, haz, hzb, neg_eq_zero.mp hz, ?_⟩
      intro x hx hnx
      simpa only [sign_neg hleft, sign_pos hright, sign_eq_one_iff, sign_eq_neg_one_iff,
        neg_pos, neg_lt_zero] using hclass x hx (neg_ne_zero.mpr hnx)
  choose z hz using hex
  refine ⟨z, ?_, hz⟩
  intro i j hij
  have hsample : t i.succ ≤ t j.castSucc := ht.monotone (by change i.val + 1 ≤ j.val; omega)
  exact ((hz i).2.1.trans_le hsample).trans (hz j).1


end KempSeparator

#print axioms KempSeparator.gap_order
#print axioms KempSeparator.sign_boundary
#print axioms KempSeparator.separator_roots
