import Mathlib.Data.List.SignVariations
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Tactic

open SignType

namespace KempVariation

theorem destutter_reverse_length {α : Type*} [DecidableEq α] (l : List α) :
    (l.reverse.destutter (· ≠ ·)).length = (l.destutter (· ≠ ·)).length := by
  have hle (v : List α) :
      (v.reverse.destutter (· ≠ ·)).length ≤ (v.destutter (· ≠ ·)).length := by
    have hs : List.Sublist ((v.reverse.destutter (· ≠ ·)).reverse) v := by
      simpa using (List.destutter_sublist (· ≠ ·) v.reverse).reverse
    have hc : ((v.reverse.destutter (· ≠ ·)).reverse).IsChain (· ≠ ·) := by
      apply List.isChain_reverse.mpr
      exact (List.isChain_destutter (· ≠ ·) v.reverse).imp (fun _ _ h => h.symm)
    simpa using List.IsChain.length_le_length_destutter_ne hs hc
  exact le_antisymm (hle l) (by simpa using hle l.reverse)

theorem signVariations_reverse {α : Type*} [Zero α] [LinearOrder α] (l : List α) :
    l.reverse.signVariations = l.signVariations := by
  unfold List.signVariations
  rw [List.map_reverse, List.filter_reverse, destutter_reverse_length]

theorem signVariations_sublist {α : Type*} [Zero α] [LinearOrder α]
    {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) : l₁.signVariations ≤ l₂.signVariations := by
  have hf : List.Sublist ((l₁.map sign).filter (· ≠ 0)) ((l₂.map sign).filter (· ≠ 0)) :=
    (h.map sign).filter _
  have hd : List.Sublist (((l₁.map sign).filter (· ≠ 0)).destutter (· ≠ ·))
      ((l₂.map sign).filter (· ≠ 0)) :=
    (List.destutter_sublist (· ≠ ·) _).trans hf
  exact Nat.sub_le_sub_right
    (List.IsChain.length_le_length_destutter_ne hd (List.isChain_destutter (· ≠ ·) _)) 1

theorem signVariations_of_sign_chain (v : List Real)
    (hn : ∀ x ∈ v, x ≠ 0) (hc : (v.map sign).IsChain (· ≠ ·)) :
    v.signVariations = v.length - 1 := by
  unfold List.signVariations
  have hf : (v.map sign).filter (· ≠ 0) = v.map sign := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    simpa only [ne_eq, sign_eq_zero_iff, decide_eq_true_eq] using hn y hy
  rw [hf, List.destutter_of_isChain _ _ hc, List.length_map]

theorem sample_bound {n : Nat} (D : Fin n → Real) (H : Real → Real)
    (J : Real → Fin n)
    (hmatch : ∀ t, H t ≠ 0 → sign (D (J t)) = sign (H t))
    (hcross : ∀ t u, u < t → H t ≠ 0 → H u ≠ 0 →
      sign (H t) ≠ sign (H u) → J t < J u)
    (samples : List Real) (hs : samples.Pairwise (· < ·)) :
    (samples.map H).signVariations ≤ (List.ofFn D).signVariations := by
  classical
  let clean := samples.reverse.filter (fun t => H t ≠ 0)
  let alts := clean.destutter (fun t u => sign (H t) ≠ sign (H u))
  have hsub : List.Sublist alts samples.reverse :=
    (List.destutter_sublist _ clean).trans List.filter_sublist
  have hn (t : Real) (ht : t ∈ alts) : H t ≠ 0 := by
    have hm := (List.destutter_sublist _ clean).subset ht
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  have htime : alts.Pairwise (fun t u => u < t) :=
    (List.pairwise_reverse.mpr hs).sublist hsub
  have hsign : alts.IsChain (fun t u => sign (H t) ≠ sign (H u)) :=
    List.isChain_destutter _ clean
  have hJchain : (alts.map J).IsChain (· < ·) := by
    apply (List.isChain_map J).mpr
    apply List.isChain_iff_getElem.mpr
    intro i hi
    exact hcross alts[i] alts[i + 1]
      (List.pairwise_iff_getElem.mp htime i (i + 1) (by omega) hi (by omega))
      (hn _ (List.getElem_mem (by omega))) (hn _ (List.getElem_mem hi))
      (List.isChain_iff_getElem.mp hsign i hi)
  have hJpair : (alts.map J).Pairwise (· < ·) := hJchain.pairwise
  have hJsub : List.Sublist (alts.map J) (List.ofFn (id : Fin n → Fin n)) := by
    apply List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset hJpair.nodup (by intro x _; simp)) hJpair
    exact List.pairwise_ofFn.mpr (fun _ _ h => h)
  have hDsub : List.Sublist (alts.map (fun t => D (J t))) (List.ofFn D) := by
    simpa only [List.map_map, List.map_ofFn, Function.comp_def, id_eq] using hJsub.map D
  have heqsign : (alts.map (fun t => D (J t))).map sign = (alts.map H).map sign := by
    simp only [List.map_map]
    exact List.map_congr_left fun t ht => hmatch t (hn t ht)
  have hvaleq : (alts.map (fun t => D (J t))).signVariations =
      (alts.map H).signVariations := List.signVariations_congr heqsign
  have haltvar : (alts.map H).signVariations = alts.length - 1 := by
    rw [signVariations_of_sign_chain]
    · rw [List.length_map]
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact hn t ht
    · rw [List.map_map]
      exact (List.isChain_map (fun t => sign (H t))).mpr hsign
  have hfilter : (((samples.reverse.map H).map sign).filter (· ≠ 0)) =
      clean.map (fun t => sign (H t)) := by
    simp [clean, List.filter_map, List.map_map, Function.comp_def, sign_eq_zero_iff]
  have hdest : alts.map (fun t => sign (H t)) =
      (clean.map (fun t => sign (H t))).destutter (· ≠ ·) :=
    List.map_destutter (fun _ _ _ _ => Iff.rfl)
  have horig : (samples.map H).signVariations = alts.length - 1 := by
    rw [← signVariations_reverse (samples.map H), ← List.map_reverse]
    unfold List.signVariations
    rw [hfilter, ← hdest, List.length_map]
  rw [horig, ← haltvar, ← hvaleq]
  exact signVariations_sublist hDsub

#print axioms destutter_reverse_length
#print axioms signVariations_reverse
#print axioms sample_bound

end KempVariation
