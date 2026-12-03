import Mathlib.Data.List.SignVariations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Proofs.FrobeniusSingleCycleFormula
import Proofs.FirstDifferingChargeEqualsFirstDifferingShiftedMoment

set_option maxHeartbeats 2000000

/- Provenance: TauCetiPartitionRowLengthsAndCount (TauCeti
b2350004c40546f72a9ed4f47921b94b9517174e, Apache-2.0),
YoungDiagram.rowLen_ofPartition and colLen_zero_ofPartition:
https://github.com/TauCetiProject/TauCeti/blob/b2350004c40546f72a9ed4f47921b94b9517174e/TauCeti/Combinatorics/Young/Partitions.lean#L48
Actual project proofs used: KempFrobenius.singleCycle_bead_normalization
from Proofs.FrobeniusSingleCycleFormula; and
FirstDifferingChargeEqualsFirstDifferingShiftedMoment. The former supplies
absolute charges after finite arithmetic; the latter supplies all charges
2 <= k < 3. No abstract charge is substituted. Exact endpoint compile exit 0
and standard-only axiom output: Final.lean / Final.log, with pins and hashes
in BuildReceipt.json. All compiled imports already exist in the controller
project. Source reading limits: all local article PDF/TeX and source-status
text read, along with relevant retained research reports; no fresh live
GitHub or original Lassalle retrieval. Local pinned supplier sources inspected.
-/

open scoped BigOperators

/- Article §6's size-six example. No numbered Alphabeta steps are supplied
for this example. We retain the exact finite shifted-row computation and
apply Proposition 3 to the first unequal moment. For the absolute charges,
the coordinator asks for Frobenius followed by coefficient evaluation. We
reuse its already proved finite bead/residue evaluation
KempFrobenius.singleCycle_bead_normalization instead of redoing the Laurent
coefficient calculation. This is an unconditional intermediate theorem of
the registered Frobenius proof, with its row and cycle-index hypotheses
checked below, and computes the identical actual Specht trace. This local
shortcut adds no prerequisite, conditional bridge, or mathematical claim.
Kemp (5.23)'s missing constant is not used; see source-status-and-corrections.
externalLeanVerifications is empty. Both project imports are registered
compiled suppliers with this project's exact Lean/library pins.
-/
namespace KempSix

def lam : Nat.Partition 6 := Nat.Partition.ofSums 6 ({4,1,1} : Multiset Nat) rfl
def mu : Nat.Partition 6 := Nat.Partition.ofSums 6 ({3,3} : Multiset Nat) rfl

lemma row_lam (i : Nat) : (YoungDiagram.ofPartition lam).rowLen i = [4,1,1].getD i 0 := by
  rw [YoungDiagram.rowLen_ofPartition]
  have hs : lam.parts.sort (· ≥ ·) = [4,1,1] := by
    change ((([4,1,1] : List Nat) : Multiset Nat).filter (fun x => x ≠ 0)).sort (· ≥ ·) = _
    have hf : ((([4,1,1] : List Nat) : Multiset Nat).filter (fun x => x ≠ 0)) = [4,1,1] := by simp
    rw [hf, Multiset.coe_sort]
    exact List.mergeSort_eq_self (r := (· ≥ ·)) (by decide)
  rw [hs]

lemma row_mu (i : Nat) : (YoungDiagram.ofPartition mu).rowLen i = [3,3].getD i 0 := by
  rw [YoungDiagram.rowLen_ofPartition]
  have hs : mu.parts.sort (· ≥ ·) = [3,3] := by
    change ((([3,3] : List Nat) : Multiset Nat).filter (fun x => x ≠ 0)).sort (· ≥ ·) = _
    have hf : ((([3,3] : List Nat) : Multiset Nat).filter (fun x => x ≠ 0)) = [3,3] := by simp
    rw [hf, Multiset.coe_sort]
    exact List.mergeSort_eq_self (r := (· ≥ ·)) (by decide)
  rw [hs]

lemma rows_lam : (YoungDiagram.ofPartition lam).colLen 0 ≤ 3 := by
  rw [YoungDiagram.colLen_zero_ofPartition]; decide
lemma rows_mu : (YoungDiagram.ofPartition mu).colLen 0 ≤ 3 := by
  rw [YoungDiagram.colLen_zero_ofPartition]; decide

noncomputable def a : Fin 3 → Real := fun i =>
  ((YoungDiagram.ofPartition lam).rowLen i.val : Real) - ((i.val+1 : Nat) : Real)
noncomputable def b : Fin 3 → Real := fun i =>
  ((YoungDiagram.ofPartition mu).rowLen i.val : Real) - ((i.val+1 : Nat) : Real)
noncomputable def P (v : Fin 3 → Real) (r : Nat) : Real := ∑ i, v i ^ r

lemma a_values : a = ![3,-1,-2] := by
  funext i
  simp only [a, row_lam]
  fin_cases i <;> norm_num
lemma b_values : b = ![2,1,-3] := by
  funext i
  simp only [b, row_mu]
  fin_cases i <;> norm_num

lemma moments_lower (r : Nat) (hr : r < 3) : P a r = P b r := by
  interval_cases r <;> norm_num [P, a_values, b_values, Fin.sum_univ_succ]
lemma moment_three : P a 3 - P b 3 = (36 : Real) := by
  norm_num [P, a_values, b_values, Fin.sum_univ_succ]

/- Expand each prefix through the symbolic membership lemma first; in
particular no concrete interval/filter is unfolded by kernel evaluation. -/
lemma prefix_three (v : Fin 3 → Real) (j : Fin 4) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.val < j.val), v i) =
      (![0, v 0, v 0 + v 1, v 0 + v 1 + v 2] : Fin 4 → Real) j := by
  fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_succ, add_assoc]

noncomputable def D : List Real := List.ofFn (fun j : Fin 4 =>
  ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.val < j.val),
    (((YoungDiagram.ofPartition lam).rowLen i.val : Real) -
      ((YoungDiagram.ofPartition mu).rowLen i.val : Real)))

lemma prefixes : D = [0,1,-1,0] := by
  unfold D
  simp_rw [prefix_three, row_lam, row_mu]
  norm_num [List.ofFn_succ]

lemma variations : D.signVariations = 1 := by
  rw [prefixes]
  norm_num [List.signVariations, sign_apply]

noncomputable def charge (nu : Nat.Partition 6) (k : Nat) : Complex :=
  LinearMap.trace Complex (TauCeti.spechtModuleℂ nu)
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) => σ.cycleType = {k}),
      (TauCeti.spechtModuleℂ nu).ρ σ) /
    (Module.finrank Complex (TauCeti.spechtModuleℂ nu) : Complex)

lemma prod_erase_as_ite {n : Nat} (i : Fin n) (f : Fin n → Complex) :
    (∏ j ∈ Finset.univ.erase i, f j) = ∏ j : Fin n, if j = i then 1 else f j := by
  classical
  rw [← Finset.filter_ne' Finset.univ i, Finset.prod_filter]
  simp only [ne_eq, ite_not]

lemma charge_lam : charge lam 3 = (4 : Complex) := by
  have h := KempFrobenius.singleCycle_bead_normalization (k := 3) (d := 3) lam rows_lam
    (by decide) (by decide)
  dsimp only at h
  change (3 : Complex) * charge lam 3 = _ at h
  simp only [YoungDiagram.betaNumber_def, row_lam, prod_erase_as_ite] at h
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Finset.prod_range_succ] at h
  linear_combination (1 / (3 : Complex)) * h

lemma charge_mu : charge mu 3 = (-8 : Complex) := by
  have h := KempFrobenius.singleCycle_bead_normalization (k := 3) (d := 3) mu rows_mu
    (by decide) (by decide)
  dsimp only at h
  change (3 : Complex) * charge mu 3 = _ at h
  simp only [YoungDiagram.betaNumber_def, row_mu, prod_erase_as_ite] at h
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Finset.prod_range_succ] at h
  linear_combination (1 / (3 : Complex)) * h

end KempSix


theorem SharpChargeSeparationAtSizeSix : (
let lam : Nat.Partition 6 :=
  Nat.Partition.ofSums 6 ({4, 1, 1} : Multiset Nat) (Eq.refl 6)
let mu : Nat.Partition 6 :=
  Nat.Partition.ofSums 6 ({3, 3} : Multiset Nat) (Eq.refl 6)
let row : Nat.Partition 6 → Fin 3 → Real := fun nu i =>
  (YoungDiagram.rowLen (YoungDiagram.ofPartition nu) (Fin.val i) : Real)
let a : Fin 3 → Real := fun i => row lam i - ((Fin.val i + 1 : Nat) : Real)
let b : Fin 3 → Real := fun i => row mu i - ((Fin.val i + 1 : Nat) : Real)
let P : (Fin 3 → Real) → Nat → Real := fun v r =>
  Finset.sum (Finset.univ : Finset (Fin 3)) (fun i => v i ^ r)
let D : List Real := List.ofFn (fun j : Fin 4 =>
  Finset.sum
    (Finset.filter (fun i : Fin 3 => Fin.val i < Fin.val j)
      (Finset.univ : Finset (Fin 3)))
    (fun i => row lam i - row mu i))
let s : Nat := List.signVariations D
let t : Nat.Partition 6 → Nat → Complex := fun nu k =>
  let S := TauCeti.spechtModuleℂ nu
  let cycleClass : Finset (Equiv.Perm (Fin 6)) :=
    Finset.filter
      (fun σ : Equiv.Perm (Fin 6) =>
        Equiv.Perm.cycleType σ = ({k} : Multiset Nat))
      (Finset.univ : Finset (Equiv.Perm (Fin 6)))
  let T : Module.End Complex S :=
    Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
  LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
List.tail D = ([1, -1, 0] : List Real) ∧
s = 1 ∧
P a 2 = P b 2 ∧
P a 3 - P b 3 = (36 : Real) ∧
(∀ k : Nat, 2 ≤ k → k < 3 → t lam k = t mu k) ∧
t lam 3 = (4 : Complex) ∧
t mu 3 = (-8 : Complex) ∧
t lam 3 ≠ t mu 3 ∧
s + 2 = 3
) :=
(by
  classical
  intro lam mu row a b P D s t
  have hD : D = ([0,1,-1,0] : List Real) := KempSix.prefixes
  have hs : s = 1 := KempSix.variations
  have hlow (r : Nat) (hr : r < 3) : P a r = P b r :=
    KempSix.moments_lower r hr
  have hthree : P a 3 - P b 3 = (36 : Real) := KempSix.moment_three
  have hne : P a 3 ≠ P b 3 := by
    intro he
    rw [he, sub_self] at hthree
    norm_num at hthree
  have hbridge := FirstDifferingChargeEqualsFirstDifferingShiftedMoment
    6 lam mu 3 KempSix.rows_lam KempSix.rows_mu 3 (by decide) (by decide) hlow hne
  have hTL : t lam 3 = (4 : Complex) := KempSix.charge_lam
  have hTM : t mu 3 = (-8 : Complex) := KempSix.charge_mu
  refine ⟨?_, hs, hlow 2 (by decide), hthree, hbridge.1, hTL, hTM, ?_, ?_⟩
  · rw [hD]; rfl
  · rw [hTL, hTM]; norm_num
  · omega
)
