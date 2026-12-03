import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.List.SignVariations

noncomputable def SharpChargeSeparationAtSizeSix : Prop :=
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

#check SharpChargeSeparationAtSizeSix
