import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.Combinatorics.Young.BetaNumbers
import Mathlib.RingTheory.LaurentSeries

noncomputable section
open scoped Classical

def ReviewedEndpoint : Prop :=
∀ (n : Nat) (lam : Nat.Partition n) (d : Nat),
  YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0 ≤ d →
  ∀ (k : Nat), 2 ≤ k → k ≤ n →
  let S := TauCeti.spechtModuleℂ lam
  let cycleClass : Finset (Equiv.Perm (Fin n)) :=
    Finset.filter
      (fun σ : Equiv.Perm (Fin n) =>
        Equiv.Perm.cycleType σ = ({k} : Multiset Nat))
      (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let T : Module.End Complex S :=
    Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
  let t : Complex :=
    LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
  let a : Fin d → Complex := fun i =>
    (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val i) : Complex) -
      ((Fin.val i + 1 : Nat) : Complex)
  let z : LaurentSeries Complex := HahnSeries.single (-1 : Int) (1 : Complex)
  let F : LaurentSeries Complex → LaurentSeries Complex := fun x =>
    Finset.prod (Finset.univ : Finset (Fin d))
      (fun i => (x - HahnSeries.C (a i)) /
        (x + HahnSeries.C ((Fin.val i + 1 : Nat) : Complex)))
  t = -((1 : Complex) / (k : Complex) ^ 2) *
    HahnSeries.coeff
      ((Finset.prod (Finset.range k)
          (fun h => z - HahnSeries.C (h : Complex))) *
        F (z - HahnSeries.C (k : Complex)) / F z)
      (1 : Int)

#check ReviewedEndpoint
