import Mathlib.RingTheory.LaurentSeries
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace KempFrobenius

/- Local padding cancellation for the existing FrobeniusSingleCycleFormula
endpoint. No new prerequisite or character assumption. This implements the
coordinator's finite-alternant route's padding cancellation, with arbitrary d,k.
All differences are in a commutative ring, never truncated natural subtraction.
Mathlib 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. -/

lemma paddingZ_sub_ne_zero (c : ℂ) :
    (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries ℂ) - HahnSeries.C c ≠ 0 := by
  intro h
  have hc := congrArg (fun f : LaurentSeries ℂ => f.coeff (-1)) h
  simp [HahnSeries.coeff_sub, HahnSeries.C_apply] at hc

lemma paddingZ_add_ne_zero (c : ℂ) :
    (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries ℂ) + HahnSeries.C c ≠ 0 := by
  have h := paddingZ_sub_ne_zero (-c)
  simpa only [map_neg, sub_neg_eq_add] using h

lemma falling_shift_mul {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (∏ h ∈ Finset.range k, (x - (h : R))) * (x + 1) =
      (∏ h ∈ Finset.range k, (x + 1 - (h : R))) * (x + 1 - (k : R)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    calc
      _ = ((∏ h ∈ Finset.range k, (x - (h : R))) * (x + 1)) * (x - k) := by ring
      _ = _ := by rw [ih]; ring

lemma padding_range_cross {R : Type*} [CommRing R] (x : R) (d k : ℕ) :
    (∏ h ∈ Finset.range k, (x - (h : R))) *
        (∏ i ∈ Finset.range d, (x + (i : R) + 1)) =
      (∏ h ∈ Finset.range k, (x + (d : R) - (h : R))) *
        (∏ i ∈ Finset.range d, (x - (k : R) + (i : R) + 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    have hs := falling_shift_mul (x + (d : R)) k
    calc
      _ = ((∏ h ∈ Finset.range k, (x - (h : R))) *
          (∏ i ∈ Finset.range d, (x + (i : R) + 1))) * (x + d + 1) := by ring
      _ = ((∏ h ∈ Finset.range k, (x + (d : R) - (h : R))) *
          (x + d + 1)) *
          (∏ i ∈ Finset.range d, (x - (k : R) + (i : R) + 1)) := by rw [ih]; ring
      _ = ((∏ h ∈ Finset.range k, (x + d + 1 - (h : R))) * (x + d + 1 - k)) *
          (∏ i ∈ Finset.range d, (x - (k : R) + (i : R) + 1)) := by rw [hs]
      _ = _ := by simp only [add_assoc]; ring

lemma padding_quotient_cancel {K : Type*} [Field K] (P Q A B C D : K)
    (hB : B ≠ 0) (hC : C ≠ 0) (_hD : D ≠ 0) (h : P * D = Q * B) :
    P * (A / B) / (C / D) = Q * (A / C) := by
  field_simp [hB, hC]
  linear_combination A * h

/-- Exact rewrite of the original F expression to the residue helper's input.
The proof uses no distinctness assumption on a and no size relation on d,k. -/
lemma padding_laurent_cancel {d : ℕ} (a : Fin d → ℂ) (k : ℕ) :
    let z : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1
    let F : LaurentSeries ℂ → LaurentSeries ℂ := fun x =>
      ∏ i : Fin d, (x - HahnSeries.C (a i)) /
        (x + HahnSeries.C ((i.val + 1 : ℕ) : ℂ))
    (∏ h ∈ Finset.range k, (z - HahnSeries.C (h : ℂ))) *
        F (z - HahnSeries.C (k : ℂ)) / F z =
      (∏ h ∈ Finset.range k, (z + HahnSeries.C ((d : ℂ) - (h : ℂ)))) *
        ∏ i : Fin d, (z - HahnSeries.C (a i + (k : ℂ))) /
          (z - HahnSeries.C (a i)) := by
  let z : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1
  let P := ∏ h ∈ Finset.range k, (z - HahnSeries.C (h : ℂ))
  let Q := ∏ h ∈ Finset.range k, (z + HahnSeries.C ((d : ℂ) - (h : ℂ)))
  let A := ∏ i : Fin d, (z - HahnSeries.C (a i + (k : ℂ)))
  let B := ∏ i : Fin d, (z - HahnSeries.C (k : ℂ) +
    HahnSeries.C ((i.val + 1 : ℕ) : ℂ))
  let C := ∏ i : Fin d, (z - HahnSeries.C (a i))
  let D := ∏ i : Fin d, (z + HahnSeries.C ((i.val + 1 : ℕ) : ℂ))
  have hB : B ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have h := paddingZ_add_ne_zero (((i.val + 1 : ℕ) : ℂ) - (k : ℂ))
    convert h using 1 ; simp only [map_sub] ; ring
  have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => paddingZ_sub_ne_zero (a i))
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ =>
    paddingZ_add_ne_zero ((i.val + 1 : ℕ) : ℂ))
  have hc : P * D = Q * B := by
    dsimp only [P, D, Q, B]
    simp only [map_natCast, map_sub, Nat.cast_add, Nat.cast_one, map_add, map_one]
    simp only [← add_assoc]
    rw [← Finset.prod_range (fun i : ℕ => z + (i : LaurentSeries ℂ) + 1),
      ← Finset.prod_range (fun i : ℕ => z - (k : LaurentSeries ℂ) + (i : LaurentSeries ℂ) + 1)]
    convert padding_range_cross z d k using 1 ; congr 1 ;
      apply Finset.prod_congr rfl ; intros ; ring
  have hshift : (∏ i : Fin d,
      (z - HahnSeries.C (k : ℂ) - HahnSeries.C (a i)) /
        (z - HahnSeries.C (k : ℂ) + HahnSeries.C ((i.val + 1 : ℕ) : ℂ))) = A / B := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [map_add]
    congr 1
    ring
  change P * (∏ i : Fin d,
      (z - HahnSeries.C (k : ℂ) - HahnSeries.C (a i)) /
        (z - HahnSeries.C (k : ℂ) + HahnSeries.C ((i.val + 1 : ℕ) : ℂ))) /
      (∏ i : Fin d, (z - HahnSeries.C (a i)) /
        (z + HahnSeries.C ((i.val + 1 : ℕ) : ℂ))) =
      Q * ∏ i : Fin d, (z - HahnSeries.C (a i + (k : ℂ))) /
        (z - HahnSeries.C (a i))
  rw [hshift, Finset.prod_div_distrib, Finset.prod_div_distrib]
  exact padding_quotient_cancel P Q A B C D hB hC hD hc

end KempFrobenius
#print axioms KempFrobenius.paddingZ_sub_ne_zero
#print axioms KempFrobenius.paddingZ_add_ne_zero
#print axioms KempFrobenius.padding_range_cross

#print axioms KempFrobenius.padding_laurent_cancel
