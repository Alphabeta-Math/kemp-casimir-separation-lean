import TauCeti.Combinatorics.Young.Partitions
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/- Reused verbatim from the supplied local CheckedEightyMoments.lean:
rows, partitions, row identities, rational certificates, and real casts.
Article section 6, unnumbered size-80 example: exact finite arithmetic.
No numbered English proof steps apply to this calculation. -/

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


end KempEighty

#print axioms KempEighty.rational_moments_six
#print axioms KempEighty.rational_moment_seven
#print axioms KempEighty.moment_cast
#print axioms KempEighty.real_moments_six
#print axioms KempEighty.real_moment_seven
