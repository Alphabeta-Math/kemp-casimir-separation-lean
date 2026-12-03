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




theorem checked_opposite_connection :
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

#print axioms checked_opposite_connection
