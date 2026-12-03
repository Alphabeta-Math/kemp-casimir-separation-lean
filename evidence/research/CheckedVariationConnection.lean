import Mathlib.Data.List.SignVariations
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Tactic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

namespace KempDraft

private theorem prefix_card {d : ℕ} (j : Fin (d + 1)) :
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

private theorem positive_prefix {d : ℕ} (a : Fin d → ℝ) (ha : Antitone a) (t : ℝ) :
    ∃ j : Fin (d + 1), ∀ i : Fin d, t < a i ↔ i.val < j.val := by
  classical
  have hlow : IsLowerSet {i : Fin d | t < a i} := by
    intro i j hij hj
    exact lt_of_lt_of_le hj (ha hij)
  rcases hlow.eq_univ_or_Iio with hu | ⟨j, hj⟩
  · refine ⟨Fin.last d, ?_⟩
    intro i
    have hi : t < a i := by
      have hm : i ∈ (Set.univ : Set (Fin d)) := Set.mem_univ i
      rw [← hu] at hm
      exact hm
    exact ⟨fun _ => i.isLt, fun _ => hi⟩
  · refine ⟨j.castSucc, ?_⟩
    intro i
    have hm : t < a i ↔ i ∈ Set.Iio j := by
      change i ∈ {x : Fin d | t < a x} ↔ i ∈ Set.Iio j
      rw [hj]
    exact hm

/-- One-list form of the exact prefix-envelope identity in the source. -/
theorem prefix_envelope {d : ℕ} (a : Fin d → ℝ) (ha : Antitone a) (t : ℝ) :
    (∑ i : Fin d, max (a i - t) 0) =
      Finset.sup' (Finset.univ : Finset (Fin (d + 1))) Finset.univ_nonempty
        (fun j : Fin (d + 1) =>
          (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), a i) -
            (j.val : ℝ) * t) := by
  classical
  let C : Fin (d + 1) → ℝ := fun j =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), a i) -
      (j.val : ℝ) * t
  have hc (j : Fin (d + 1)) :
      C j = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), (a i - t) := by
    dsimp [C]
    rw [Finset.sum_sub_distrib, Finset.sum_const, prefix_card, nsmul_eq_mul]
  have hupper (j : Fin (d + 1)) : C j ≤ ∑ i : Fin d, max (a i - t) 0 := by
    rw [hc]
    calc
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), max (a i - t) 0 := by
        exact Finset.sum_le_sum fun i _ => le_max_left _ _
      _ ≤ ∑ i : Fin d, max (a i - t) 0 := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => le_max_right _ _)
  obtain ⟨j, hj⟩ := positive_prefix a ha t
  have heq : (∑ i : Fin d, max (a i - t) 0) = C j := by
    rw [hc, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val < j.val
    · simp only [h, ite_true]
      exact max_eq_left (sub_nonneg.mpr (hj i |>.mpr h).le)
    · simp only [h, ite_false]
      exact max_eq_right (sub_nonpos.mpr (le_of_not_gt (fun hi => h ((hj i).mp hi))))
  change (∑ i : Fin d, max (a i - t) 0) = Finset.sup' Finset.univ Finset.univ_nonempty C
  apply le_antisymm
  · rw [heq]
    exact Finset.le_sup' C (Finset.mem_univ j)
  · exact Finset.sup'_le Finset.univ_nonempty C (fun k _ => hupper k)

end KempDraft

theorem PrefixEnvelopeIdentity : ∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b → ∀ (t : Real),
  (Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (a i - t) (0 : Real)) =
    Finset.sup' (Finset.univ : Finset (Fin (d + 1))) Finset.univ_nonempty
      (fun j : Fin (d + 1) =>
        Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) a -
        (Fin.val j : Real) * t)) ∧
  (Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (b i - t) (0 : Real)) =
    Finset.sup' (Finset.univ : Finset (Fin (d + 1))) Finset.univ_nonempty
      (fun j : Fin (d + 1) =>
        Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) b -
        (Fin.val j : Real) * t)) :=
by
  intro d a b ha hb t
  exact ⟨KempDraft.prefix_envelope a ha t, KempDraft.prefix_envelope b hb t⟩




theorem OppositeSamplesMaximizerOrdering :
∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b →
  let A : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) a
  let B : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) b
  let F_a : Real → Real := fun x =>
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (a i - x) (0 : Real))
  let F_b : Real → Real := fun x =>
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (b i - x) (0 : Real))
  let H : Real → Real := fun x => F_a x - F_b x
  ∀ (t u : Real), u < t → ∀ (j k : Fin (d + 1)),
    (0 < H t → H u < 0 →
      A j - (Fin.val j : Real) * t = F_a t →
      B k - (Fin.val k : Real) * u = F_b u →
      0 < A j - B j ∧ A k - B k < 0 ∧ j < k) ∧
    (H t < 0 → 0 < H u →
      B j - (Fin.val j : Real) * t = F_b t →
      A k - (Fin.val k : Real) * u = F_a u →
      A j - B j < 0 ∧ 0 < A k - B k ∧ j < k) := by
  intro d a b ha hb A B Fa Fb H t u hut j k
  have hboundA (r : Fin (d + 1)) (x : Real) :
      A r - (r.val : Real) * x ≤ Fa x := by
    change _ ≤ Finset.sum (Finset.univ : Finset (Fin d))
      (fun i => max (a i - x) 0)
    rw [(PrefixEnvelopeIdentity d a b ha hb x).1]
    exact Finset.le_sup' (fun q : Fin (d + 1) => A q - (q.val : Real) * x)
      (Finset.mem_univ r)
  have hboundB (r : Fin (d + 1)) (x : Real) :
      B r - (r.val : Real) * x ≤ Fb x := by
    change _ ≤ Finset.sum (Finset.univ : Finset (Fin d))
      (fun i => max (b i - x) 0)
    rw [(PrefixEnvelopeIdentity d a b ha hb x).2]
    exact Finset.le_sup' (fun q : Fin (d + 1) => B q - (q.val : Real) * x)
      (Finset.mem_univ r)
  constructor
  · intro hpos hneg hj hk
    change 0 < Fa t - Fb t at hpos
    change Fa u - Fb u < 0 at hneg
    have hBjt := hboundB j t
    have hAkt := hboundA k t
    have hAju := hboundA j u
    have hBku := hboundB k u
    have hBkt := hboundB k t
    have hAku := hboundA k u
    refine ⟨by linarith, by linarith, ?_⟩
    by_contra hnot
    have hk' : (k.val : Real) ≤ (j.val : Real) := by
      exact_mod_cast (show k.val ≤ j.val from le_of_not_gt hnot)
    have hmul := mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hut.le)
    nlinarith
  · intro hneg hpos hj hk
    change Fa t - Fb t < 0 at hneg
    change 0 < Fa u - Fb u at hpos
    have hAjt := hboundA j t
    have hBkt := hboundB k t
    have hBju := hboundB j u
    have hAku := hboundA k u
    have hAkt := hboundA k t
    have hBku := hboundB k u
    refine ⟨by linarith, by linarith, ?_⟩
    by_contra hnot
    have hk' : (k.val : Real) ≤ (j.val : Real) := by
      exact_mod_cast (show k.val ≤ j.val from le_of_not_gt hnot)
    have hmul := mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hut.le)
    nlinarith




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


end KempVariation

theorem checked_variation_connection :
∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b →
  let A : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) a
  let B : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) b
  let H : Real → Real := fun t =>
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (a i - t) (0 : Real)) -
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (b i - t) (0 : Real))
  let s : Nat :=
    List.signVariations (List.ofFn (fun j : Fin (d + 1) => A j - B j))
  ∀ (samples : List Real),
    List.Pairwise (fun x y : Real => x < y) samples →
    List.signVariations (List.map H samples) ≤ s := by
  classical
  intro d a b ha hb A B H s samples hs
  let Fa (t : Real) := ∑ i : Fin d, max (a i - t) 0
  let Fb (t : Real) := ∑ i : Fin d, max (b i - t) 0
  have hexA (t : Real) : ∃ j : Fin (d + 1), A j - (j.val : Real) * t = Fa t := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin (d + 1) => A j - (j.val : Real) * t)
    exact ⟨j, hj.symm.trans (PrefixEnvelopeIdentity d a b ha hb t).1.symm⟩
  have hexB (t : Real) : ∃ j : Fin (d + 1), B j - (j.val : Real) * t = Fb t := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin (d + 1) => B j - (j.val : Real) * t)
    exact ⟨j, hj.symm.trans (PrefixEnvelopeIdentity d a b ha hb t).2.symm⟩
  let JA (t : Real) := Classical.choose (hexA t)
  let JB (t : Real) := Classical.choose (hexB t)
  have hJA (t : Real) : A (JA t) - ((JA t).val : Real) * t = Fa t :=
    Classical.choose_spec (hexA t)
  have hJB (t : Real) : B (JB t) - ((JB t).val : Real) * t = Fb t :=
    Classical.choose_spec (hexB t)
  let J (t : Real) := if 0 < H t then JA t else JB t
  have hboundA (r : Fin (d + 1)) (t : Real) : A r - (r.val : Real) * t ≤ Fa t := by
    change _ ≤ ∑ i : Fin d, max (a i - t) 0
    rw [(PrefixEnvelopeIdentity d a b ha hb t).1]
    exact Finset.le_sup' (fun j : Fin (d + 1) => A j - (j.val : Real) * t) (Finset.mem_univ r)
  have hboundB (r : Fin (d + 1)) (t : Real) : B r - (r.val : Real) * t ≤ Fb t := by
    change _ ≤ ∑ i : Fin d, max (b i - t) 0
    rw [(PrefixEnvelopeIdentity d a b ha hb t).2]
    exact Finset.le_sup' (fun j : Fin (d + 1) => B j - (j.val : Real) * t) (Finset.mem_univ r)
  have hmatch : ∀ t, H t ≠ 0 →
      SignType.sign (A (J t) - B (J t)) = SignType.sign (H t) := by
    intro t ht
    by_cases hp : 0 < H t
    · have harg := hJA t
      have hbnd := hboundB (JA t) t
      have hd : 0 < A (JA t) - B (JA t) := by
        change 0 < Fa t - Fb t at hp
        linarith
      simpa only [J, ite_eq_left hp, sign_pos hd, sign_pos hp]
    · have hn : H t < 0 := lt_of_le_of_ne (le_of_not_gt hp) ht
      have harg := hJB t
      have hbnd := hboundA (JB t) t
      have hd : A (JB t) - B (JB t) < 0 := by
        change Fa t - Fb t < 0 at hn
        linarith
      simpa only [J, ite_eq_right hp, sign_neg hd, sign_neg hn]
  have hcross : ∀ t u, u < t → H t ≠ 0 → H u ≠ 0 →
      SignType.sign (H t) ≠ SignType.sign (H u) → J t < J u := by
    intro t u hut ht hu hne
    by_cases htp : 0 < H t
    · by_cases hup : 0 < H u
      · exact False.elim (hne (by rw [sign_pos htp, sign_pos hup]))
      · have hun : H u < 0 := lt_of_le_of_ne (le_of_not_gt hup) hu
        have hjk := ((OppositeSamplesMaximizerOrdering d a b ha hb t u hut
          (JA t) (JB u)).1 htp hun (hJA t) (hJB u)).2.2
        simpa only [J, ite_eq_left htp, ite_eq_right hup] using hjk
    · have htn : H t < 0 := lt_of_le_of_ne (le_of_not_gt htp) ht
      by_cases hup : 0 < H u
      · have hjk := ((OppositeSamplesMaximizerOrdering d a b ha hb t u hut
          (JB t) (JA u)).2 htn hup (hJB t) (hJA u)).2.2
        simpa only [J, ite_eq_right htp, ite_eq_left hup] using hjk
      · have hun : H u < 0 := lt_of_le_of_ne (le_of_not_gt hup) hu
        exact False.elim (hne (by rw [sign_neg htn, sign_neg hun]))
  exact KempVariation.sample_bound (fun j => A j - B j) H J hmatch hcross samples hs

#print axioms checked_variation_connection
