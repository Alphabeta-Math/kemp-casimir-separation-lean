import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

def PrefixEnvelopeIdentity : Prop :=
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

#check PrefixEnvelopeIdentity
