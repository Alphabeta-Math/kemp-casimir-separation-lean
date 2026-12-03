import TauCeti.Combinatorics.Young.Partitions

/- Internal helpers for SharpChargeSeparationAtSizeEighty, article §6.
No numbered proof steps occur for this example. The supplied row definitions
and proofs are reused verbatim. Only the finite row connection is checked.
Supplier: TauCeti b2350004c40546f72a9ed4f47921b94b9517174e,
Apache-2.0; mathlib 048fffa1dbcd080d3058fab41d8c188168595c22.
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

theorem rowsLam_sum : rowsLam.sum = 80 := by decide

theorem rowsMu_sum : rowsMu.sum = 80 := by decide

theorem colLen_lam : (YoungDiagram.ofPartition lam).colLen 0 = 16 := by
  rw [YoungDiagram.colLen_zero_ofPartition]
  decide

theorem colLen_mu : (YoungDiagram.ofPartition mu).colLen 0 = 15 := by
  rw [YoungDiagram.colLen_zero_ofPartition]
  decide

theorem colLen_lam_le : (YoungDiagram.ofPartition lam).colLen 0 ≤ 16 := by
  rw [colLen_lam]

theorem colLen_mu_le : (YoungDiagram.ofPartition mu).colLen 0 ≤ 16 := by
  rw [colLen_mu]
  decide

-- Explicitly expose the constructors in the selected endpoint.
theorem literal_row_lam (i : Nat) :
    (YoungDiagram.ofPartition
      (Nat.Partition.ofSums 80
        (([16, 12, 12, 8, 4, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1] : List Nat) :
          Multiset Nat) (by decide))).rowLen i =
    ([16, 12, 12, 8, 4, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1] : List Nat).getD i 0 :=
  row_lam i

theorem literal_row_mu (i : Nat) :
    (YoungDiagram.ofPartition
      (Nat.Partition.ofSums 80
        (([15, 15, 9, 7, 6, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2] : List Nat) :
          Multiset Nat) (by decide))).rowLen i =
    ([15, 15, 9, 7, 6, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2] : List Nat).getD i 0 :=
  row_mu i

theorem padded_last_mu : (YoungDiagram.ofPartition mu).rowLen 15 = 0 := by
  rw [row_mu]
  rfl

end KempEighty

#print axioms KempEighty.row_lam
#print axioms KempEighty.row_mu
#print axioms KempEighty.rowsLam_sum
#print axioms KempEighty.rowsMu_sum
#print axioms KempEighty.colLen_lam
#print axioms KempEighty.colLen_mu
#print axioms KempEighty.colLen_lam_le
#print axioms KempEighty.colLen_mu_le
#print axioms KempEighty.literal_row_lam
#print axioms KempEighty.literal_row_mu
#print axioms KempEighty.padded_last_mu
