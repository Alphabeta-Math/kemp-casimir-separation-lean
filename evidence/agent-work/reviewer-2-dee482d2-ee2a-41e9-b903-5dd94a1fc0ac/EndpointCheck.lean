import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.List.SignVariations

noncomputable section

def EndpointCheck : Prop :=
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
let s : Nat := List.signVariations
  (List.ofFn (fun j : Fin 17 =>
    Finset.sum
      (Finset.filter (fun i : Fin 16 => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin 16)))
      (fun i =>
        (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
        (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real))))
let t : Nat.Partition 80 → Nat → Complex := fun nu k =>
  let S := TauCeti.spechtModuleℂ nu
  let cycleClass : Finset (Equiv.Perm (Fin 80)) :=
    Finset.filter
      (fun σ : Equiv.Perm (Fin 80) =>
        Equiv.Perm.cycleType σ = ({k} : Multiset Nat))
      (Finset.univ : Finset (Equiv.Perm (Fin 80)))
  let T : Module.End Complex S :=
    Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
  LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
List.sum rowsLam = 80 ∧
List.sum rowsMu = 80 ∧
s = 5 ∧
(∀ r : Nat, r ≤ 6 → P a r = P b r) ∧
P a 7 - P b 7 = (38102400 : Real) ∧
(∀ k : Nat, 2 ≤ k → k < 7 → t lam k = t mu k) ∧
t lam 7 = (872000 : Complex) ∧
t mu 7 = (-4571200 : Complex) ∧
t lam 7 - t mu 7 = (38102400 : Complex) / (7 : Complex) ∧
t lam 7 ≠ t mu 7 ∧
(7 : Nat) = s + 2

#check EndpointCheck
