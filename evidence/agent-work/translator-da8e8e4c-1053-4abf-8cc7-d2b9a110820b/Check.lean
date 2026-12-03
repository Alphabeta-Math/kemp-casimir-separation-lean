import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Data.List.SignVariations
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat

def ExactArithmeticChecksThroughSizeThirtyFive : Prop :=
(Finset.sum (Finset.Icc (2 : Nat) 35)
    (fun n : Nat => Nat.choose (Fintype.card (Nat.Partition n)) 2) =
  (341967682 : Nat)) ∧
∀ (n : Nat), 2 ≤ n → n ≤ 35 →
  ∀ (lam mu : Nat.Partition n), lam ≠ mu →
    let d : Nat := Nat.max
      (YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0)
      (YoungDiagram.colLen (YoungDiagram.ofPartition mu) 0)
    let a : Fin d → Int := fun i =>
      (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Int) -
        ((Fin.val i + 1 : Nat) : Int)
    let b : Fin d → Int := fun i =>
      (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Int) -
        ((Fin.val i + 1 : Nat) : Int)
    let D : Fin (d + 1) → Int := fun j =>
      Finset.sum
        (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
          (Finset.univ : Finset (Fin d)))
        (fun i => a i - b i)
    let s : Nat := List.signVariations (List.ofFn D)
    let P : (Fin d → Int) → Nat → Int := fun v r =>
      Finset.sum (Finset.univ : Finset (Fin d)) (fun i => v i ^ r)
    ∃ m : Nat, 2 ≤ m ∧ m ≤ s + 2 ∧ P a m ≠ P b m

#check ExactArithmeticChecksThroughSizeThirtyFive
