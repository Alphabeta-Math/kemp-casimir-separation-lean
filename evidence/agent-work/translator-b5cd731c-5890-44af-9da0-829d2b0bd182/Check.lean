import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Choose.Basic

def CorrectedThirdCycleClassSumNormalization : Prop :=
∀ (n : Nat) (lam : Nat.Partition n), 3 ≤ n →
  let S := TauCeti.spechtModuleℂ lam
  let cycleClass : Finset (Equiv.Perm (Fin n)) :=
    Finset.filter
      (fun σ : Equiv.Perm (Fin n) =>
        Equiv.Perm.cycleType σ = ({3} : Multiset Nat))
      (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let T : Module.End Complex S :=
    Finset.sum cycleClass (fun σ => FDRep.ρ S σ)
  let t : Complex :=
    LinearMap.trace Complex S T / (Module.finrank Complex S : Complex)
  t =
    Finset.sum (YoungDiagram.cells (YoungDiagram.ofPartition lam))
      (fun c : Nat × Nat => (((Prod.snd c : Nat) : Complex) - ((Prod.fst c : Nat) : Complex)) ^ 2) -
    (Nat.choose n 2 : Complex)


#print CorrectedThirdCycleClassSumNormalization
#print axioms CorrectedThirdCycleClassSumNormalization
