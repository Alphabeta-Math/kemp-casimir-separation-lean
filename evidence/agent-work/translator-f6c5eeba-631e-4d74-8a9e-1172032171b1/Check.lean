import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.Combinatorics.Young.BetaNumbers
import Mathlib.GroupTheory.Perm.Cycle.Type

noncomputable def FirstDifferingChargeEqualsFirstDifferingShiftedMoment : Prop :=
∀ (n : Nat) (lam mu : Nat.Partition n) (d : Nat),
  YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0 ≤ d →
  YoungDiagram.colLen (YoungDiagram.ofPartition mu) 0 ≤ d →
  let a : Fin d → Real := fun i =>
    (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
      ((Fin.val i + 1 : Nat) : Real)
  let b : Fin d → Real := fun i =>
    (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real) -
      ((Fin.val i + 1 : Nat) : Real)
  let P : (Fin d → Real) → Nat → Real := fun v r =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i => v i ^ r)
  let t : Nat.Partition n → Nat → Complex := fun nu k =>
    let S := TauCeti.spechtModuleℂ nu
    let cycleClass : Finset (Equiv.Perm (Fin n)) :=
      Finset.filter
        (fun σ : Equiv.Perm (Fin n) =>
          Equiv.Perm.cycleType σ = ({k} : Multiset Nat))
        (Finset.univ : Finset (Equiv.Perm (Fin n)))
    let T : Module.End Complex S :=
      Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
    LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
  ∀ (m : Nat), 2 ≤ m → m ≤ n →
    (∀ (r : Nat), r < m → P a r = P b r) →
    P a m ≠ P b m →
    (∀ (k : Nat), 2 ≤ k → k < m → t lam k = t mu k) ∧
    t lam m - t mu m = Complex.ofReal ((P a m - P b m) / (m : Real)) ∧
    t lam m - t mu m ≠ (0 : Complex)

#check FirstDifferingChargeEqualsFirstDifferingShiftedMoment
