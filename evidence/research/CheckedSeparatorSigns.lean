import Mathlib.Basic.Sign.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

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

#print axioms root_cutoff
#print axioms sign_prod_cutoff
#print axioms alternating_power
#print axioms neg_one_pow_cancel

end KempSeparator
