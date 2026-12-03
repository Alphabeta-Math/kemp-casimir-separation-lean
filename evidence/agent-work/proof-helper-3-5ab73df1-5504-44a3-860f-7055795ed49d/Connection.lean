import MomentSupport

/- Exact translated moment component; all lets retained verbatim. -/
theorem checked_eighty_moment_connection :
let rowsLam : List Nat :=
  [16, 12, 12, 8, 4, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1]
let rowsMu : List Nat :=
  [15, 15, 9, 7, 6, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2]
let lam : Nat.Partition 80 :=
  Nat.Partition.ofSums 80 (rowsLam : Multiset Nat) (by decide)
let mu : Nat.Partition 80 :=
  Nat.Partition.ofSums 80 (rowsMu : Multiset Nat) (by decide)
let a : Fin 16 → Real := fun i =>
  (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
    ((Fin.val i + 1 : Nat) : Real)
let b : Fin 16 → Real := fun i =>
  (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real) -
    ((Fin.val i + 1 : Nat) : Real)
let P : (Fin 16 → Real) → Nat → Real := fun v r =>
  Finset.sum (Finset.univ : Finset (Fin 16)) (fun i => v i ^ r)
(∀ r : Nat, r ≤ 6 → P a r = P b r) ∧
P a 7 - P b 7 = (38102400 : Real) ∧
P a 7 ≠ P b 7 ∧
(∀ r : Nat, r < 7 → P a r = P b r) := by
  intro rowsLam rowsMu lam mu a b P
  have hPa (r : Nat) : P a r = KempEighty.realMoment KempEighty.rowsLam r := by
    change (∑ i : Fin 16,
      (((YoungDiagram.ofPartition KempEighty.lam).rowLen i.val : Real) -
        ((i.val + 1 : Nat) : Real)) ^ r) = _
    simp only [KempEighty.row_lam, KempEighty.realMoment]
  have hPb (r : Nat) : P b r = KempEighty.realMoment KempEighty.rowsMu r := by
    change (∑ i : Fin 16,
      (((YoungDiagram.ofPartition KempEighty.mu).rowLen i.val : Real) -
        ((i.val + 1 : Nat) : Real)) ^ r) = _
    simp only [KempEighty.row_mu, KempEighty.realMoment]
  have hMom (r : Nat) (hr : r ≤ 6) : P a r = P b r := by
    rw [hPa r, hPb r]
    exact KempEighty.real_moments_six r hr
  have hP7 : P a 7 - P b 7 = (38102400 : Real) := by
    rw [hPa 7, hPb 7]
    exact KempEighty.real_moment_seven
  have hmne : P a 7 ≠ P b 7 := by
    intro he
    rw [he, sub_self] at hP7
    norm_num at hP7
  exact ⟨hMom, hP7, hmne, fun r hr => hMom r (Nat.le_of_lt_succ hr)⟩

#print axioms checked_eighty_moment_connection
