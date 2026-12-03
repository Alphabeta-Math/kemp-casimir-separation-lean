import Mathlib.Tactic
import Proofs.PrefixEnvelopeIdentity

set_option maxHeartbeats 2000000

theorem OppositeSamplesMaximizerOrdering : (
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
      A j - B j < 0 ∧ 0 < A k - B k ∧ j < k)
) :=
(by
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
    nlinarith)
