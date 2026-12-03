import Mathlib.Data.List.SignVariations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Proofs.FirstDifferingChargeEqualsFirstDifferingShiftedMoment

/- Article §6, size-80 example (no numbered proof steps). We retain its exact
finite arithmetic, padded shifted rows, actual Specht class-sum charges,
and first-differing-moment reduction. The route's proposed coefficient
recurrence for the two absolute charges is replaced by the registered
KempFrobenius.singleCycle_bead_normalization: it evaluates the same
Frobenius character through a finite rational bead sum. This avoids a
second derivation of coefficients; all row-count and cycle-index bounds
are supplied below. No permutation enumeration or abstract charge occurs.

The internal evidence/research/eighty-connection-request.json calculations
are reused and their final connection is repaired to expose the named
partition definitions before row rewriting. They are internal artifacts,
not external Lean proofs; externalLeanVerifications in context is empty.
The formerly conditional lower-charge connection is discharged using the
registered FirstDifferingChargeEqualsFirstDifferingShiftedMoment theorem.
Kemp's defective illustrative (5.23) is not used; see the source-status
report. No English endpoint or prerequisite is changed.
-/

namespace KempEighty

def rowsLam : List Nat := [16, 12, 12, 8, 4, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1]
def rowsMu : List Nat := [15, 15, 9, 7, 6, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2]
def lam : Nat.Partition 80 := Nat.Partition.ofSums 80 (rowsLam : Multiset Nat) (by decide)
def mu : Nat.Partition 80 := Nat.Partition.ofSums 80 (rowsMu : Multiset Nat) (by decide)

theorem row_lam (i : Nat) : (YoungDiagram.ofPartition lam).rowLen i = rowsLam.getD i 0 := by
  rw [YoungDiagram.rowLen_ofPartition]
  have hs : lam.parts.sort (· ≥ ·) = rowsLam := by
    change (((rowsLam : Multiset Nat).filter (fun x => x ≠ 0)).sort (· ≥ ·)) = rowsLam
    have hf : (rowsLam : Multiset Nat).filter (fun x => x ≠ 0) = rowsLam := by simp [rowsLam]
    rw [hf, Multiset.coe_sort]
    exact List.mergeSort_eq_self (r := (· ≥ ·)) (by decide)
  rw [hs]

theorem row_mu (i : Nat) : (YoungDiagram.ofPartition mu).rowLen i = rowsMu.getD i 0 := by
  rw [YoungDiagram.rowLen_ofPartition]
  have hs : mu.parts.sort (· ≥ ·) = rowsMu := by
    change (((rowsMu : Multiset Nat).filter (fun x => x ≠ 0)).sort (· ≥ ·)) = rowsMu
    have hf : (rowsMu : Multiset Nat).filter (fun x => x ≠ 0) = rowsMu := by simp [rowsMu]
    rw [hf, Multiset.coe_sort]
    exact List.mergeSort_eq_self (r := (· ≥ ·)) (by decide)
  rw [hs]

noncomputable def charge (nu : Nat.Partition 80) (k : Nat) : Complex :=
  LinearMap.trace Complex (TauCeti.spechtModuleℂ nu)
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 80) => σ.cycleType = {k}),
      (TauCeti.spechtModuleℂ nu).ρ σ) /
    (Module.finrank Complex (TauCeti.spechtModuleℂ nu) : Complex)

theorem prod_erase_as_ite {n : Nat} (i : Fin n) (f : Fin n → Complex) :
    (∏ j ∈ Finset.univ.erase i, f j) = ∏ j : Fin n, if j = i then 1 else f j := by
  classical
  rw [← Finset.filter_ne' Finset.univ i, Finset.prod_filter]
  simp only [ne_eq, ite_not]

def rationalBeadSum (rows : List Nat) (k : Nat) : Rat :=
  let a : Fin 16 → Rat := fun i => (rows.getD i.val 0 : Rat) - ((i.val + 1 : Nat) : Rat)
  let beta : Fin 16 → Nat := fun i => rows.getD i.val 0 + (15 - i.val)
  ∑ i : Fin 16, (∏ h ∈ Finset.range k, ((beta i : Rat) - (h : Rat))) *
    ∏ j ∈ Finset.univ.erase i, (a i - a j - (k : Rat)) / (a i - a j)

theorem bead_cast (rows : List Nat) (k : Nat) :
    (rationalBeadSum rows k : Complex) =
      ∑ i : Fin 16,
        (∏ h ∈ Finset.range k, (((rows.getD i.val 0 + (15 - i.val) : Nat) : Complex) - (h : Complex))) *
        ∏ j ∈ Finset.univ.erase i,
          (((rows.getD i.val 0 : Complex) - ((i.val + 1 : Nat) : Complex)) -
            ((rows.getD j.val 0 : Complex) - ((j.val + 1 : Nat) : Complex)) - (k : Complex)) /
          (((rows.getD i.val 0 : Complex) - ((i.val + 1 : Nat) : Complex)) -
            ((rows.getD j.val 0 : Complex) - ((j.val + 1 : Nat) : Complex))) := by
  dsimp [rationalBeadSum]
  push_cast
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem rational_lam_seven : rationalBeadSum rowsLam 7 = (6104000 : Rat) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem rational_mu_seven : rationalBeadSum rowsMu 7 = (-31998400 : Rat) := by
  decide +kernel

theorem charge_lam_seven : charge lam 7 = (872000 : Complex) := by
  have hrows : (YoungDiagram.ofPartition lam).colLen 0 ≤ 16 := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    decide
  have h := KempFrobenius.singleCycle_bead_normalization (k := 7) (d := 16) lam hrows
    (by decide) (by decide)
  dsimp only at h
  change (7 : Complex) * charge lam 7 = _ at h
  have he : (7 : Complex) * charge lam 7 = (rationalBeadSum rowsLam 7 : Complex) := by
    rw [bead_cast]
    simpa only [YoungDiagram.betaNumber_def, row_lam, Nat.reduceSub] using h
  rw [rational_lam_seven] at he
  norm_num at he
  linear_combination (1 / (7 : Complex)) * he

theorem charge_mu_seven : charge mu 7 = (-4571200 : Complex) := by
  have hrows : (YoungDiagram.ofPartition mu).colLen 0 ≤ 16 := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    decide
  have h := KempFrobenius.singleCycle_bead_normalization (k := 7) (d := 16) mu hrows
    (by decide) (by decide)
  dsimp only at h
  change (7 : Complex) * charge mu 7 = _ at h
  have he : (7 : Complex) * charge mu 7 = (rationalBeadSum rowsMu 7 : Complex) := by
    rw [bead_cast]
    simpa only [YoungDiagram.betaNumber_def, row_mu, Nat.reduceSub] using h
  rw [rational_mu_seven] at he
  norm_num at he
  linear_combination (1 / (7 : Complex)) * he


end KempEighty

namespace KempEighty

def rationalMoment (rows : List Nat) (r : Nat) : Rat :=
  ∑ i : Fin 16, ((rows.getD i.val 0 : Rat) - ((i.val + 1 : Nat) : Rat)) ^ r

def realMoment (rows : List Nat) (r : Nat) : Real :=
  ∑ i : Fin 16, ((rows.getD i.val 0 : Real) - ((i.val + 1 : Nat) : Real)) ^ r

theorem moment_cast (rows : List Nat) (r : Nat) :
    (rationalMoment rows r : Real) = realMoment rows r := by
  dsimp [rationalMoment, realMoment]
  push_cast
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem rational_moments_six : ∀ r : Fin 7, rationalMoment rowsLam r.val = rationalMoment rowsMu r.val := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem rational_moment_seven : rationalMoment rowsLam 7 - rationalMoment rowsMu 7 = (38102400 : Rat) := by
  decide +kernel

theorem real_moments_six (r : Nat) (hr : r ≤ 6) : realMoment rowsLam r = realMoment rowsMu r := by
  have h := congrArg (fun x : Rat => (x : Real)) (rational_moments_six ⟨r, by omega⟩)
  simpa only [moment_cast] using h

theorem real_moment_seven : realMoment rowsLam 7 - realMoment rowsMu 7 = (38102400 : Real) := by
  calc
    _ = ((rationalMoment rowsLam 7 - rationalMoment rowsMu 7 : Rat) : Real) := by
      simp only [Rat.cast_sub, moment_cast]
    _ = _ := by rw [rational_moment_seven]; norm_num

def rationalPrefix (rowsA rowsB : List Nat) (j : Fin 17) : Rat :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin 16 => i.val < j.val),
    ((rowsA.getD i.val 0 : Rat) - (rowsB.getD i.val 0 : Rat))

def realPrefix (rowsA rowsB : List Nat) (j : Fin 17) : Real :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin 16 => i.val < j.val),
    ((rowsA.getD i.val 0 : Real) - (rowsB.getD i.val 0 : Real))

theorem prefix_cast (rowsA rowsB : List Nat) (j : Fin 17) :
    (rationalPrefix rowsA rowsB j : Real) = realPrefix rowsA rowsB j := by
  dsimp [rationalPrefix, realPrefix]
  push_cast
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem rational_variations : (List.ofFn (rationalPrefix rowsLam rowsMu)).signVariations = 5 := by
  decide +kernel

theorem real_variations : (List.ofFn (realPrefix rowsLam rowsMu)).signVariations = 5 := by
  have hl : List.ofFn (realPrefix rowsLam rowsMu) =
      (List.ofFn (rationalPrefix rowsLam rowsMu)).map (fun x : Rat => (x : Real)) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    exact (prefix_cast rowsLam rowsMu j).symm
  rw [hl]
  have hs (x : Rat) : SignType.sign (x : Real) = SignType.sign x := by
    simp only [sign_apply, Rat.cast_pos, Rat.cast_lt_zero]
  exact (List.signVariations_map hs _).trans rational_variations


end KempEighty
