import TauCeti.Combinatorics.Young.Partitions
import Mathlib.Data.List.SignVariations
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/- Size-80 endpoint, article §6 unnumbered example. Local connection only:
   retain all prefixes 0,...,16, the filtered sets, and the padded mu row.
   Arithmetic and casting helpers copied from supplied Support.lean.
   No numbered English proof step is translated or reviewed. -/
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

-- Rewrite rows while the finite filter and its prefix index remain symbolic.
theorem translated_prefix_eq (j : Fin 17) :
    Finset.sum
      (Finset.filter (fun i : Fin 16 => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin 16)))
      (fun i =>
        (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
        (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real)) =
      realPrefix rowsLam rowsMu j := by
  simp only [realPrefix, row_lam, row_mu]

theorem translated_prefix_list_eq :
    List.ofFn (fun j : Fin 17 =>
      Finset.sum
        (Finset.filter (fun i : Fin 16 => Fin.val i < Fin.val j)
          (Finset.univ : Finset (Fin 16)))
        (fun i =>
          (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
          (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real))) =
      List.ofFn (realPrefix rowsLam rowsMu) := by
  apply congrArg List.ofFn
  funext j
  exact translated_prefix_eq j

theorem translated_variations :
    List.signVariations
      (List.ofFn (fun j : Fin 17 =>
        Finset.sum
          (Finset.filter (fun i : Fin 16 => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin 16)))
          (fun i =>
            (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
            (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real)))) = 5 := by
  rw [translated_prefix_list_eq]
  exact real_variations

-- The statement's literal let bindings, with no hypotheses or endpoint change.
theorem exact_translated_s :
    let rowsLam : List Nat :=
      [16, 12, 12, 8, 4, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1]
    let rowsMu : List Nat :=
      [15, 15, 9, 7, 6, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2]
    let lam : Nat.Partition 80 :=
      Nat.Partition.ofSums 80 (rowsLam : Multiset Nat) (by decide)
    let mu : Nat.Partition 80 :=
      Nat.Partition.ofSums 80 (rowsMu : Multiset Nat) (by decide)
    let s : Nat := List.signVariations
      (List.ofFn (fun j : Fin 17 =>
        Finset.sum
          (Finset.filter (fun i : Fin 16 => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin 16)))
          (fun i =>
            (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
            (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real))))
    s = 5 := by
  exact translated_variations

-- Small boundary certificates make padding and the two zero endpoints explicit.
theorem mu_padding : (YoungDiagram.ofPartition mu).rowLen 15 = 0 := by
  rw [row_mu]
  rfl

theorem rational_prefix_boundaries :
    rationalPrefix rowsLam rowsMu (0 : Fin 17) = 0 ∧
    rationalPrefix rowsLam rowsMu (16 : Fin 17) = 0 := by
  decide +kernel

end KempEighty

#print axioms KempEighty.prefix_cast
#print axioms KempEighty.rational_variations
#print axioms KempEighty.real_variations
#print axioms KempEighty.translated_prefix_eq
#print axioms KempEighty.exact_translated_s
#print axioms KempEighty.mu_padding
#print axioms KempEighty.rational_prefix_boundaries
