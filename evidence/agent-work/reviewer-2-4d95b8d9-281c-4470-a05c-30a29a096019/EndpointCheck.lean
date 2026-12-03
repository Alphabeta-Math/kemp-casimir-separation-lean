import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

def translatedEndpoint : Prop :=
∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b → ∀ (t : Real),
  (Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (a i - t) (0 : Real)) =
    Finset.sup' (Finset.univ : Finset (Fin (d + 1))) Finset.univ_nonempty
      (fun j : Fin (d + 1) =>
        Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) a -
        (Fin.val j : Real) * t)) ∧
  (Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (b i - t) (0 : Real)) =
    Finset.sup' (Finset.univ : Finset (Fin (d + 1))) Finset.univ_nonempty
      (fun j : Fin (d + 1) =>
        Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) b -
        (Fin.val j : Real) * t))

#check translatedEndpoint
#check @Finset.sup'
#check @Antitone
