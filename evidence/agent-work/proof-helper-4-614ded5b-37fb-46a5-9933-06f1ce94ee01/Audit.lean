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

/- Proof provenance and route disposition:
Native suppliers used: VariationContraction (and its checked
KempVariation.signVariations_of_sign_chain), ContinuousNonnegativeZeroIntegral.
PrefixEnvelopeIdentity is an existing dependency of VariationContraction;
its prefix bounds/attainment are also reproduced by the checked local
KempRecovery helper, as authorized by the supplied route.
Existing local artifacts incorporated, not external proof dependencies:
CheckedHingeRecovery.lean SHA256
78dd0cff4e461ae7442b31ee895c12804405d374fa7e24188802145757de6a3a.
The complete prior worker Final.lean at
/home/lazyinspirit/Projects/kemp-casimir-separation-lean/evidence/agent-work/
proof-main-bb58358b-45e2-44bf-8355-068d8d1e9326/Final.lean has SHA256
f15b62e24e0f2a823c6969d818a819591a1edca6666dfd9cd77d9a4d03f998f5.
Its support body was exactly the previous.support supplied in context.json;
we reused and recompiled that body and the exact reviewed endpoint here.
The inherited CheckedSeparatorAssembly hash is omitted: the current source
has changed (current SHA256
668bbe2c2bc1ae8a76cf48aca6c5ee8f9b98bad4deac57e171848defcdb02dfb),
so its current receipt is not used as evidence for the older body.
All geometric hypotheses are proved locally, not assumed by a conditional
connection. externalLeanVerifications is empty. No different-version import
or unchecked adapter is used. Existing project imports supply the native
prerequisites; no additional compiled closure is required.
Local receipt: /tmp/lean-agent-r0115A/Final.lean and Final.log;
shared compilation slot, Lean v4.36.0-rc2, exit 0, endpoint axioms exactly
[propext, Classical.choice, Quot.sound]. Library pin is stated below.
The coordinator repair asks for four concrete helper tasks; these are scoped
checks of the supplied completed proof chain, not new plan prerequisites.
There is no known mathematical or compilation blocker at this endpoint.
Mathlib meaningful suppliers: intervalIntegral.integral_nonneg and
Polynomial.natDegree_finsetProd_X_sub_C_eq_card, pinned to
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0.
Coordinator review note: the finite-mesh route is locally repaired using the
already checked maximal-sample geometry, matching the supplied project note
evidence/research/continuous-separator-route.txt (Steps 1--5). This preserves the English Step 3
zero-gap/product argument and eliminates the need for affine mesh lemmas;
there is no new plan item, prerequisite, or assumed endpoint. Maximality
excludes any unrecorded sign excursion, while continuity supplies a separating
zero via a supremum even for plateaus. No use of MomentSeparation occurs.
-/
/-
Article Theorem 2, Steps 2--3. Reuses the checked local hinge-recovery and
separator geometry artifacts. The coordinator's finite mesh is replaced by
maximal alternating samples: VariationContraction bounds their length, so a
maximum exists; inserting two samples forbids sign backtracking in each gap.
Taking a supremum then chooses a zero in that gap, including zero plateaus.
This realizes the article's compressed sign blocks without enumerating cells.
It preserves the signed-product construction and uses no moment separation.
No defect in the article's Step 3 was identified. The source correction to
Kemp (5.23) concerns the later character bridge and does not enter here.
-/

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


open SignType

namespace KempSeparator

theorem root_cutoff {c : Nat} (z : Fin c → Real) (hz : StrictMono z) (x : Real) :
    ∃ j : Fin (c + 1), ∀ i : Fin c, z i < x ↔ i.val < j.val := by
  classical
  have hlow : IsLowerSet {i : Fin c | z i < x} := by
    intro i j hij hj
    exact lt_of_le_of_lt (hz.monotone hij) hj
  rcases hlow.eq_univ_or_Iio with hu | ⟨j, hj⟩
  · refine ⟨Fin.last c, ?_⟩
    intro i
    have hi : z i < x := by
      have hm : i ∈ (Set.univ : Set (Fin c)) := Set.mem_univ i
      rw [← hu] at hm
      exact hm
    exact ⟨fun _ => i.isLt, fun _ => hi⟩
  · refine ⟨j.castSucc, ?_⟩
    intro i
    have hm : z i < x ↔ i ∈ Set.Iio j := by
      change i ∈ {k : Fin c | z k < x} ↔ i ∈ Set.Iio j
      rw [hj]
    exact hm

private theorem prefix_card {c : Nat} (j : Fin (c + 1)) :
    (Finset.univ.filter (fun i : Fin c => i.val < j.val)).card = j.val := by
  classical
  by_cases h : j.val < c
  · let k : Fin c := ⟨j.val, h⟩
    have he : Finset.univ.filter (fun i : Fin c => i.val < j.val) = Finset.Iio k := by
      ext i
      simp [Fin.lt_def, k]
    rw [he, Fin.card_Iio]
  · have hj : j.val = c := by omega
    have he : Finset.univ.filter (fun i : Fin c => i.val < j.val) = Finset.univ := by
      ext i
      simp [hj]
    rw [he]
    simp [hj]

theorem sign_prod_cutoff {c : Nat} (z : Fin c → Real) (x : Real) (j : Fin (c + 1))
    (hcut : ∀ i, z i < x ↔ i.val < j.val) (hne : ∀ i, x ≠ z i) :
    sign (∏ i : Fin c, (x - z i)) = (-1 : SignType) ^ (c - j.val) := by
  classical
  change (signHom : Real →*₀ SignType) (∏ i : Fin c, (x - z i)) = _
  rw [map_prod]
  have hs (i : Fin c) : sign (x - z i) = if i.val < j.val then 1 else -1 := by
    by_cases hi : i.val < j.val
    · rw [ite_eq_left hi]
      exact sign_pos (sub_pos.mpr ((hcut i).mpr hi))
    · rw [ite_eq_right hi]
      have hzx : ¬z i < x := fun h => hi ((hcut i).mp h)
      have hxz : x < z i := lt_of_le_of_ne (le_of_not_gt hzx) (hne i)
      exact sign_neg (sub_neg.mpr hxz)
  change (∏ i : Fin c, sign (x - z i)) = _
  simp_rw [hs]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, one_mul]
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin c))) (fun i => i.val < j.val)
  rw [prefix_card] at hcard
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  have he : (Finset.univ.filter (fun i : Fin c => ¬i.val < j.val)).card = c - j.val := by omega
  rw [he]

theorem opposite_signs {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) :
    b = (-1 : SignType) * a := by
  cases a <;> cases b <;> simp_all

theorem alternating_power {c : Nat} (e : Fin (c + 1) → SignType)
    (hn : ∀ i, e i ≠ 0) (ha : ∀ i : Fin c, e i.castSucc ≠ e i.succ) :
    ∀ j : Fin (c + 1), e j = (-1 : SignType) ^ j.val * e 0 := by
  intro j
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    calc
      e i.succ = (-1 : SignType) * e i.castSucc := opposite_signs (hn _) (hn _) (ha i)
      _ = (-1 : SignType) * ((-1 : SignType) ^ i.val * e 0) := by
        simpa using congrArg (fun v : SignType => (-1 : SignType) * v) ih
      _ = (-1 : SignType) ^ i.succ.val * e 0 := by
        rw [Fin.val_succ, pow_succ]
        ac_rfl

theorem neg_one_pow_cancel (c j : Nat) (h : j ≤ c) :
    (-1 : SignType) ^ c * (-1 : SignType) ^ (c - j) = (-1 : SignType) ^ j := by
  have hp : (-1 : SignType) ^ c = (-1 : SignType) ^ (c - j) * (-1 : SignType) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel h]
  have hs : (-1 : SignType) ^ (c - j) * (-1 : SignType) ^ (c - j) = 1 := by
    rw [← mul_pow, show (-1 : SignType) * (-1 : SignType) = 1 from rfl, one_pow]
  rw [hp]
  calc
    _ = ((-1 : SignType) ^ (c - j) * (-1 : SignType) ^ (c - j)) * (-1 : SignType) ^ j := by ac_rfl
    _ = _ := by rw [hs, one_mul]


end KempSeparator

namespace KempSeparator

theorem cutoff_sign_match {H : Real → Real} {c : Nat} (t : Fin (c + 1) → Real)
    (ht : StrictMono t) (hn : ∀ i, H (t i) ≠ 0)
    (ha : ∀ i : Fin c, sign (H (t i.castSucc)) ≠ sign (H (t i.succ)))
    (hmax : ∀ m, Witness H m → m ≤ c) (z : Fin c → Real)
    (hz : ∀ i : Fin c, t i.castSucc < z i ∧ z i < t i.succ ∧ H (z i) = 0 ∧
      ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ), H x ≠ 0 →
        ((sign (H x) = sign (H (t i.castSucc)) ↔ x < z i) ∧
          (sign (H x) = sign (H (t i.succ)) ↔ z i < x)))
    (j : Fin (c + 1)) (x : Real) (hnx : H x ≠ 0)
    (hcut : ∀ i, z i < x ↔ i.val < j.val) : sign (H x) = sign (H (t j)) := by
  rcases lt_trichotomy x (t j) with hlt | heq | hgt
  · by_cases hj : j.val = 0
    · have he : j = 0 := Fin.ext hj
      subst j
      exact (maximal_exterior_signs t ht hn ha hmax).1 x hlt hnx
    · let i : Fin c := ⟨j.val - 1, by omega⟩
      have his : i.succ = j := Fin.ext (by dsimp [i]; omega)
      have hroot : z i < x := (hcut i).mpr (by dsimp [i]; omega)
      have hxl : t i.castSucc < x := (hz i).1.trans hroot
      have hxr : x < t i.succ := by rw [his]; exact hlt
      have hs := ((hz i).2.2.2 x ⟨hxl.le, hxr.le⟩ hnx).2.mpr hroot
      simpa only [his] using hs
  · rw [heq]
  · by_cases hj : j.val = c
    · have he : j = Fin.last c := Fin.ext (by simpa using hj)
      subst j
      exact (maximal_exterior_signs t ht hn ha hmax).2 x hgt hnx
    · let i : Fin c := ⟨j.val, by omega⟩
      have hic : i.castSucc = j := Fin.ext rfl
      have hnot : ¬z i < x := by
        intro h
        have hi := (hcut i).mp h
        dsimp [i] at hi
        omega
      have hxne : x ≠ z i := by
        intro h
        apply hnx
        rw [h, (hz i).2.2.1]
      have hroot : x < z i := lt_of_le_of_ne (le_of_not_gt hnot) hxne
      have hxl : t i.castSucc < x := by rw [hic]; exact hgt
      have hxr : x < t i.succ := hroot.trans (hz i).2.1
      have hs := ((hz i).2.2.2 x ⟨hxl.le, hxr.le⟩ hnx).1.mpr hroot
      simpa only [hic] using hs


end KempSeparator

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


end KempRecovery

namespace KempSeparator

/-- Article Step 3: choose one zero in each compressed sign gap and orient the product. -/
theorem separating_product {H : Real → Real} {s : Nat}
    (hH : Continuous H) (hnonzero : ∃ x, H x ≠ 0)
    (hbound : ∀ samples : List Real, samples.Pairwise (· < ·) →
      (samples.map H).signVariations ≤ s) :
    ∃ (c : Nat) (z : Fin c → Real) (ε : Real) (q : Polynomial Real),
      c ≤ s ∧ StrictMono z ∧ (∀ i, H (z i) = 0) ∧
      (ε = 1 ∨ ε = -1) ∧
      q = Polynomial.C ε * ∏ i : Fin c, (Polynomial.X - Polynomial.C (z i)) ∧
      q.natDegree = c ∧
      (∀ x, 0 ≤ q.eval x * H x) ∧ (∀ x, H x ≠ 0 → 0 < q.eval x * H x) := by
  classical
  obtain ⟨c, hcs, ⟨t, ht, hn, ha⟩, hmax⟩ := maximal_samples hnonzero hbound
  obtain ⟨z, hzmono, hz⟩ := separator_roots hH t ht hn ha hmax
  let e : SignType := (-1 : SignType) ^ c * sign (H (t 0))
  have hsignnonzero (i) : sign (H (t i)) ≠ 0 := by
    simpa only [ne_eq, sign_eq_zero_iff] using hn i
  have hen : e ≠ 0 := mul_ne_zero (pow_ne_zero c (by decide)) (hsignnonzero 0)
  let ε : Real := (e : Real)
  have heps : ε = 1 ∨ ε = -1 := by
    cases he : e <;> simp_all [ε]
  have hesign : sign ε = e := by
    cases he : e <;> simp [ε, he]
  have hepsn : ε ≠ 0 := by rcases heps with he | he <;> simp [he]
  let q : Polynomial Real := Polynomial.C ε *
    ∏ i : Fin c, (Polynomial.X - Polynomial.C (z i))
  have hdegree : q.natDegree = c := by
    dsimp [q]
    rw [Polynomial.natDegree_C_mul hepsn]
    simp
  have hpositive (x : Real) (hnx : H x ≠ 0) : 0 < q.eval x * H x := by
    have hxroot (i : Fin c) : x ≠ z i := by
      intro hx
      exact hnx (hx ▸ (hz i).2.2.1)
    obtain ⟨j, hcut⟩ := root_cutoff z hzmono x
    have hHsign := cutoff_sign_match t ht hn ha hmax z hz j x hnx hcut
    have halt := alternating_power (fun i => sign (H (t i))) hsignnonzero ha j
    have hqsign : sign (q.eval x) = sign (H x) := by
      have heval : q.eval x = ε * ∏ i : Fin c, (x - z i) := by
        simp [q, Polynomial.eval_prod]
      rw [heval, sign_mul, hesign, sign_prod_cutoff z x j hcut hxroot]
      rw [hHsign, halt]
      dsimp [e]
      calc
        _ = ((-1 : SignType) ^ c * (-1 : SignType) ^ (c - j.val)) * sign (H (t 0)) := by ac_rfl
        _ = _ := by rw [neg_one_pow_cancel c j.val (by omega)]
    rcases lt_or_gt_of_ne hnx with hneg | hpos
    · have hq : q.eval x < 0 := sign_eq_neg_one_iff.mp (hqsign.trans (sign_neg hneg))
      exact mul_pos_of_neg_of_neg hq hneg
    · have hq : 0 < q.eval x := sign_eq_one_iff.mp (hqsign.trans (sign_pos hpos))
      exact mul_pos hq hpos
  refine ⟨c, z, ε, q, hcs, hzmono, fun i => (hz i).2.2.1, heps, rfl, hdegree, ?_, hpositive⟩
  intro x
  by_cases hx : H x = 0
  · simp [hx]
  · exact (hpositive x hx).le

end KempSeparator

theorem SeparatingPolynomialForHingeDifference : (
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
) :=
by
  classical
  intro d a b ha hb hab hsum P s H M hnonneg hupper _hattain _hmom
  -- Article Step 2: continuity, compact support, and nonvanishing.
  -- The moment premise is intentionally unused: Step 3 constructs q independently.
  have hH : Continuous H := by
    dsimp [H]
    fun_prop
  have hleft (x : Real) (hx : x ≤ 0) : H x = 0 := by
    have hma (i : Fin d) : max (a i - x) 0 = a i - x :=
      max_eq_left (sub_nonneg.mpr (hx.trans (hnonneg i).1))
    have hmb (i : Fin d) : max (b i - x) 0 = b i - x :=
      max_eq_left (sub_nonneg.mpr (hx.trans (hnonneg i).2))
    dsimp [H]
    simp_rw [hma, hmb]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum]
    exact sub_self _
  have hright (x : Real) (hx : M ≤ x) : H x = 0 := by
    have hma (i : Fin d) : max (a i - x) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr ((hupper i).1.trans hx))
    have hmb (i : Fin d) : max (b i - x) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr ((hupper i).2.trans hx))
    dsimp [H]
    simp_rw [hma, hmb]
    simp
  obtain ⟨x, hx⟩ : ∃ x : Real, H x ≠ 0 :=
    KempRecovery.hinge_difference_nonzero a b ha hb hab
  have hx0 : 0 < x := lt_of_not_ge (fun h => hx (hleft x h))
  have hxM : x < M := lt_of_not_ge (fun h => hx (hright x h))
  have hM : 0 < M := hx0.trans hxM
  -- Article Step 3: the verified maximal-sample geometry realizes compressed
  -- sign blocks, including a zero plateau; no cell-affinity assumption is needed.
  have hbound : ∀ samples : List Real, samples.Pairwise (· < ·) →
      (samples.map H).signVariations ≤ s := VariationContraction d a b ha hb
  obtain ⟨c, z, ε, q, hcs, hzmono, hz, heps, hq, hdeg, hnonnegative, hpositive⟩ :=
    KempSeparator.separating_product hH ⟨x, hx⟩ hbound
  refine ⟨c, z, ε, q, hcs, hzmono, hz, heps, hq, hdeg, hnonnegative, hpositive, ?_⟩
  have hi : 0 ≤ intervalIntegral (fun t : Real => q.eval t * H t) 0 M
      MeasureTheory.volume :=
    intervalIntegral.integral_nonneg hM.le (fun t _ => hnonnegative t)
  apply lt_of_le_of_ne hi
  intro hzero
  have hall := ContinuousNonnegativeZeroIntegral 0 M (fun t : Real => q.eval t * H t)
    hM (q.continuous.mul hH).continuousOn (fun t _ => hnonnegative t) hzero.symm
  have hvanish := hall x ⟨hx0.le, hxM.le⟩
  exact (ne_of_gt (hpositive x hx)) hvanish

#print axioms SeparatingPolynomialForHingeDifference


-- Exact supplied endpoint connection (no translation changes).
example : (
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
) := SeparatingPolynomialForHingeDifference

#print axioms VariationContraction
#print axioms PrefixEnvelopeIdentity
#print axioms ContinuousNonnegativeZeroIntegral
#print axioms KempRecovery.hinge_injective
#print axioms KempSeparator.separating_product
#check intervalIntegral.integral_nonneg
#check Polynomial.natDegree_finsetProd_X_sub_C_eq_card
