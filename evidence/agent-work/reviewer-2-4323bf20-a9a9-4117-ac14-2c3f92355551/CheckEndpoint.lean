import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.Combinatorics.Young.Partitions

noncomputable def CheckedEndpoint :
∀ (n : Nat) (lam : Nat.Partition n) (N : Nat),
      Σ numerator : MvPolynomial (Fin N) Int,
      Σ denominator : MvPolynomial (Fin N) Int,
      { s : MvPolynomial (Fin N) Int //
        numerator = Matrix.det (Matrix.of (fun i j : Fin N =>
          (MvPolynomial.X i : MvPolynomial (Fin N) Int) ^
            (YoungDiagram.rowLen (YoungDiagram.ofPartition lam) (Fin.val j) +
              (N - 1 - Fin.val j)))) ∧
        denominator = Matrix.det (Matrix.of (fun i j : Fin N =>
          (MvPolynomial.X i : MvPolynomial (Fin N) Int) ^ (N - 1 - Fin.val j))) ∧
        denominator ≠ 0 ∧
        (YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0 ≤ N →
          algebraMap (MvPolynomial (Fin N) Int) (FractionRing (MvPolynomial (Fin N) Int)) s =
            algebraMap (MvPolynomial (Fin N) Int) (FractionRing (MvPolynomial (Fin N) Int)) numerator /
            algebraMap (MvPolynomial (Fin N) Int) (FractionRing (MvPolynomial (Fin N) Int)) denominator) ∧
        (N < YoungDiagram.colLen (YoungDiagram.ofPartition lam) 0 → s = 0) ∧
        (N = 0 → numerator = 1 ∧ denominator = 1) } :=
fun n lam N => by
    let μ := YoungDiagram.ofPartition lam
    let numerator : MvPolynomial (Fin N) Int := TauCeti.alternant (Fin N) Int
      (fun j => YoungDiagram.rowLen μ (Fin.val j) + (N - 1 - Fin.val j))
    let denominator : MvPolynomial (Fin N) Int := TauCeti.alternant (Fin N) Int
      (fun j => N - 1 - Fin.val j)
    let s : MvPolynomial (Fin N) Int := TauCeti.diagramSchurPoly N Int μ
    have hden : denominator ≠ 0 :=
      TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase N)
    refine ⟨numerator, denominator, s, rfl, rfl, hden, ?_, ?_, ?_⟩
    · intro h
      have hmul : s * denominator = numerator := by
        simpa only [s, numerator, denominator, YoungDiagram.betaNumber_def] using
          (TauCeti.diagramSchurPoly_mul_alternant (R := Int) N μ h)
      apply (eq_div_iff (show algebraMap (MvPolynomial (Fin N) Int)
          (FractionRing (MvPolynomial (Fin N) Int)) denominator ≠ 0 from
            (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin N) Int)
              (FractionRing (MvPolynomial (Fin N) Int)))).mpr hden)).mpr
      exact (map_mul (algebraMap (MvPolynomial (Fin N) Int)
        (FractionRing (MvPolynomial (Fin N) Int))) s denominator).symm.trans
          (congrArg (algebraMap (MvPolynomial (Fin N) Int)
            (FractionRing (MvPolynomial (Fin N) Int))) hmul)
    · intro h
      exact TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (R := Int) h

    · intro h
      subst N
      simp only [numerator, denominator, TauCeti.alternant_def, Matrix.det_isEmpty, and_self]

#print axioms CheckedEndpoint
#check YoungDiagram.rowLen_ofPartition
#check YoungDiagram.colLen_zero_ofPartition
