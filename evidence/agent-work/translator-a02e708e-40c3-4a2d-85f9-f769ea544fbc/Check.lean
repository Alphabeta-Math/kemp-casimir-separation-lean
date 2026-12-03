import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.Combinatorics.Young.BetaNumbers
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.SignVariations

/-- Statement elaboration only: this is not a theorem proof. -/
noncomputable def KempChargeSeparationBound : Prop :=
∀ (n : Nat) (lam mu : Nat.Partition n), lam ≠ mu →
  let rows : Nat.Partition n → Nat := fun nu =>
    YoungDiagram.colLen (YoungDiagram.ofPartition nu) 0
  let d : Nat := Max.max (rows lam) (rows mu)
  let s : Nat := List.signVariations
    (List.ofFn (fun j : Fin (d + 1) =>
      Finset.sum
        (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
          (Finset.univ : Finset (Fin d)))
        (fun i : Fin d =>
          (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Real) -
          (YoungDiagram.rowLen (YoungDiagram.ofPartition mu) (Fin.val i) : Real))))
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
  let bound : Prop :=
    (∃ k : Nat, 2 ≤ k ∧ k ≤ s + 2 ∧ k ≤ n ∧ t lam k ≠ t mu k) ∧
    (∀ k_deg : Nat, 1 ≤ k_deg → k_deg + 1 ≤ n →
      (∀ k : Nat, 2 ≤ k → k ≤ k_deg → t lam k = t mu k) →
      t lam (k_deg + 1) ≠ t mu (k_deg + 1) → k_deg ≤ s + 1)
  bound ∧ (∀ N : Nat, rows lam ≤ N → rows mu ≤ N → bound)

#check KempChargeSeparationBound
