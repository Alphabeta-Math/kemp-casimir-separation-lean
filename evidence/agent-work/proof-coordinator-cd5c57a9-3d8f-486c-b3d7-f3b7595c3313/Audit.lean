import Lean
import Proofs.PrefixEnvelopeIdentity
import Proofs.UnitIntervalPowerIntegral
import Proofs.ContinuousNonnegativeZeroIntegral
import Proofs.RealBinomialTheorem
import Proofs.FiniteRankSchurBialternant
import Proofs.OppositeSamplesMaximizerOrdering
import Proofs.HingeMomentIntegralIdentity
import Proofs.VariationContraction
import Proofs.FrobeniusSingleCycleFormula
import Proofs.SeparatingPolynomialForHingeDifference
import Proofs.MomentSeparation
import Proofs.ExactArithmeticChecksThroughSizeThirtyFive
import Proofs.FirstDifferingChargeEqualsFirstDifferingShiftedMoment
import Proofs.KempChargeSeparationBound
import Proofs.SharpChargeSeparationAtSizeSix
import Proofs.CorrectedThirdCycleClassSumNormalization
import Proofs.SharpChargeSeparationAtSizeEighty

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

#check (PrefixEnvelopeIdentity : (∀ (d : Nat) (a b : Fin d → Real),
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
        (Fin.val j : Real) * t))))
#print axioms PrefixEnvelopeIdentity

#check (UnitIntervalPowerIntegral : (∀ (m : Nat), MeasureTheory.IntegrableOn (fun (x : Real) => x ^ m) (Set.Icc (0 : Real) (1 : Real)) MeasureTheory.volume ∧ intervalIntegral (fun (x : Real) => x ^ m) (0 : Real) (1 : Real) MeasureTheory.volume = (1 : Real) / ((m + 1 : Nat) : Real) ∧ (0 : Real) < ((m + 1 : Nat) : Real)))
#print axioms UnitIntervalPowerIntegral

#check (ContinuousNonnegativeZeroIntegral : (∀ (a b : Real) (f : Real → Real),
      a < b →
      ContinuousOn f (Set.Icc a b) →
      (∀ x : Real, x ∈ Set.Icc a b → (0 : Real) ≤ f x) →
      intervalIntegral f a b MeasureTheory.volume = (0 : Real) →
      ∀ x : Real, x ∈ Set.Icc a b → f x = (0 : Real)))
#print axioms ContinuousNonnegativeZeroIntegral

#check (RealBinomialTheorem : (∀ (x y : Real) (n : Nat), (x + y) ^ n = Finset.sum (Finset.range (n + 1)) (fun k : Nat => (Nat.choose n k : Real) * x ^ k * y ^ (n - k))))
#print axioms RealBinomialTheorem

#check (FiniteRankSchurBialternant : (∀ (n : Nat) (lam : Nat.Partition n) (N : Nat),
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
        (N = 0 → numerator = 1 ∧ denominator = 1) }))
#print axioms FiniteRankSchurBialternant

#check (OppositeSamplesMaximizerOrdering : (∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b →
  let A : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) a
  let B : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) b
  let F_a : Real → Real := fun x =>
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (a i - x) (0 : Real))
  let F_b : Real → Real := fun x =>
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (b i - x) (0 : Real))
  let H : Real → Real := fun x => F_a x - F_b x
  ∀ (t u : Real), u < t → ∀ (j k : Fin (d + 1)),
    (0 < H t → H u < 0 →
      A j - (Fin.val j : Real) * t = F_a t →
      B k - (Fin.val k : Real) * u = F_b u →
      0 < A j - B j ∧ A k - B k < 0 ∧ j < k) ∧
    (H t < 0 → 0 < H u →
      B j - (Fin.val j : Real) * t = F_b t →
      A k - (Fin.val k : Real) * u = F_a u →
      A j - B j < 0 ∧ 0 < A k - B k ∧ j < k)))
#print axioms OppositeSamplesMaximizerOrdering

#check (HingeMomentIntegralIdentity : ((∀ (M x : Real) (r : Nat),
  (0 : Real) ≤ x → x ≤ M →
  intervalIntegral (fun t : Real => t ^ r * Max.max (x - t) (0 : Real))
      (0 : Real) M MeasureTheory.volume =
    x ^ (r + 2) / ((((r + 1 : Nat) : Real)) * (((r + 2 : Nat) : Real)))) ∧
(∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b → a ≠ b →
  Finset.sum (Finset.univ : Finset (Fin d)) a =
    Finset.sum (Finset.univ : Finset (Fin d)) b →
  let P : (Fin d → Real) → Nat → Real := fun v m =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i : Fin d => v i ^ m)
  let s : Nat := List.signVariations
    (List.ofFn (fun j : Fin (d + 1) =>
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) a -
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) b))
  let H : Real → Real := fun t =>
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (a i - t) (0 : Real)) -
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (b i - t) (0 : Real))
  ∀ (M : Real),
    (∀ i : Fin d, (0 : Real) ≤ a i ∧ (0 : Real) ≤ b i) →
    (∀ i : Fin d, a i ≤ M ∧ b i ≤ M) →
    (∃ i : Fin d, a i = M ∨ b i = M) →
    (∀ m : Nat, 2 ≤ m → m ≤ s + 2 → P a m = P b m) →
    ∀ r : Nat, r ≤ s →
      intervalIntegral (fun t : Real => t ^ r * H t)
          (0 : Real) M MeasureTheory.volume =
        (P a (r + 2) - P b (r + 2)) /
          ((((r + 1 : Nat) : Real)) * (((r + 2 : Nat) : Real))) ∧
      (P a (r + 2) - P b (r + 2)) /
          ((((r + 1 : Nat) : Real)) * (((r + 2 : Nat) : Real))) = (0 : Real))))
#print axioms HingeMomentIntegralIdentity

#check (VariationContraction : (∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b →
  let A : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) a
  let B : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) b
  let H : Real → Real := fun t =>
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (a i - t) (0 : Real)) -
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d => Max.max (b i - t) (0 : Real))
  let s : Nat :=
    List.signVariations (List.ofFn (fun j : Fin (d + 1) => A j - B j))
  ∀ (samples : List Real),
    List.Pairwise (fun x y : Real => x < y) samples →
    List.signVariations (List.map H samples) ≤ s))
#print axioms VariationContraction

#check (FrobeniusSingleCycleFormula : (∀ (n : Nat) (lam : Nat.Partition n) (d : Nat),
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
      (1 : Int)))
#print axioms FrobeniusSingleCycleFormula

#check (SeparatingPolynomialForHingeDifference : (∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b → a ≠ b →
  Finset.sum (Finset.univ : Finset (Fin d)) a =
    Finset.sum (Finset.univ : Finset (Fin d)) b →
  let P : (Fin d → Real) → Nat → Real := fun v m =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i : Fin d => v i ^ m)
  let s : Nat := List.signVariations
    (List.ofFn (fun j : Fin (d + 1) =>
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) a -
      Finset.sum
          (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
            (Finset.univ : Finset (Fin d))) b))
  let H : Real → Real := fun t =>
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (a i - t) (0 : Real)) -
    Finset.sum (Finset.univ : Finset (Fin d))
        (fun i : Fin d => Max.max (b i - t) (0 : Real))
  ∀ (M : Real),
    (∀ i : Fin d, (0 : Real) ≤ a i ∧ (0 : Real) ≤ b i) →
    (∀ i : Fin d, a i ≤ M ∧ b i ≤ M) →
    (∃ i : Fin d, a i = M ∨ b i = M) →
    (∀ m : Nat, 2 ≤ m → m ≤ s + 2 → P a m = P b m) →
    ∃ (c : Nat) (z : Fin c → Real) (ε : Real) (q : Polynomial Real),
      c ≤ s ∧
      StrictMono z ∧
      (∀ i : Fin c, H (z i) = (0 : Real)) ∧
      (ε = (1 : Real) ∨ ε = (-1 : Real)) ∧
      q = Polynomial.C ε *
        Finset.prod (Finset.univ : Finset (Fin c))
          (fun i : Fin c => (Polynomial.X : Polynomial Real) - Polynomial.C (z i)) ∧
      Polynomial.natDegree q = c ∧
      (∀ t : Real, (0 : Real) ≤ Polynomial.eval t q * H t) ∧
      (∀ t : Real, H t ≠ (0 : Real) →
        (0 : Real) < Polynomial.eval t q * H t) ∧
      (0 : Real) < intervalIntegral
        (fun t : Real => Polynomial.eval t q * H t)
        (0 : Real) M MeasureTheory.volume))
#print axioms SeparatingPolynomialForHingeDifference

#check (MomentSeparation : (∀ (d : Nat) (a b : Fin d → Real),
  Antitone a → Antitone b → a ≠ b →
  Finset.sum (Finset.univ : Finset (Fin d)) a =
    Finset.sum (Finset.univ : Finset (Fin d)) b →
  let A : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) a
  let B : Fin (d + 1) → Real := fun j =>
    Finset.sum
      (Finset.filter (fun i : Fin d => Fin.val i < Fin.val j)
        (Finset.univ : Finset (Fin d))) b
  let P : (Fin d → Real) → Nat → Real := fun v m =>
    Finset.sum (Finset.univ : Finset (Fin d)) (fun i : Fin d => v i ^ m)
  let s : Nat :=
    List.signVariations (List.ofFn (fun j : Fin (d + 1) => A j - B j))
  ∃ m : Nat, 2 ≤ m ∧ m ≤ s + 2 ∧ P a m ≠ P b m))
#print axioms MomentSeparation

#check (ExactArithmeticChecksThroughSizeThirtyFive : ((Finset.sum (Finset.Icc (2 : Nat) 35)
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
    ∃ m : Nat, 2 ≤ m ∧ m ≤ s + 2 ∧ P a m ≠ P b m))
#print axioms ExactArithmeticChecksThroughSizeThirtyFive

#check (FirstDifferingChargeEqualsFirstDifferingShiftedMoment : (∀ (n : Nat) (lam mu : Nat.Partition n) (d : Nat),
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
    t lam m - t mu m ≠ (0 : Complex)))
#print axioms FirstDifferingChargeEqualsFirstDifferingShiftedMoment

#check (KempChargeSeparationBound : (∀ (n : Nat) (lam mu : Nat.Partition n), lam ≠ mu →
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
  bound ∧ (∀ N : Nat, rows lam ≤ N → rows mu ≤ N → bound)))
#print axioms KempChargeSeparationBound

#check (SharpChargeSeparationAtSizeSix : (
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
s + 2 = 3))
#print axioms SharpChargeSeparationAtSizeSix

#check (CorrectedThirdCycleClassSumNormalization : (∀ (n : Nat) (lam : Nat.Partition n), 3 ≤ n →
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
    (Nat.choose n 2 : Complex)))
#print axioms CorrectedThirdCycleClassSumNormalization

#check (SharpChargeSeparationAtSizeEighty : (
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
(7 : Nat) = s + 2))
#print axioms SharpChargeSeparationAtSizeEighty

open Lean

def auditModule (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => Name.anonymous

partial def auditWalk (env : Environment) (own : Name) (todo : List Name)
    (seen : NameSet) (boundary : NameSet) : NameSet × NameSet := Id.run do
  match todo with
  | [] => return (seen, boundary)
  | n :: rest =>
    if seen.contains n then return auditWalk env own rest seen boundary
    let seen := seen.insert n
    if auditModule env n != own then
      return auditWalk env own rest seen (boundary.insert n)
    match env.find? n with
    | none => return auditWalk env own rest seen boundary
    | some ci =>
      let ns := ci.type.getUsedConstants.toList ++
        ((ci.value? (allowOpaque := true)).map (fun e => e.getUsedConstants.toList)).getD []
      return auditWalk env own (ns ++ rest) seen boundary

run_cmd do
  let env ← getEnv
  let mut results : Array Json := #[]
  for n in [``PrefixEnvelopeIdentity, ``UnitIntervalPowerIntegral, ``ContinuousNonnegativeZeroIntegral, ``RealBinomialTheorem, ``FiniteRankSchurBialternant, ``OppositeSamplesMaximizerOrdering, ``HingeMomentIntegralIdentity, ``VariationContraction, ``FrobeniusSingleCycleFormula, ``SeparatingPolynomialForHingeDifference, ``MomentSeparation, ``ExactArithmeticChecksThroughSizeThirtyFive, ``FirstDifferingChargeEqualsFirstDifferingShiftedMoment, ``KempChargeSeparationBound, ``SharpChargeSeparationAtSizeSix, ``CorrectedThirdCycleClassSumNormalization, ``SharpChargeSeparationAtSizeEighty] do
    let ci ← getConstInfo n
    let own := auditModule env n
    let proof := ((ci.value? (allowOpaque := true)).map (fun e => e.getUsedConstants.toList)).getD []
    let (visited, boundary) := auditWalk env own proof {} {}
    let entries := boundary.toArray.qsort Name.lt |>.map fun c => Json.mkObj [
      ("name", toJson c.toString), ("module", toJson (auditModule env c).toString)]
    results := results.push (Json.mkObj [
      ("id", toJson n.toString), ("module", toJson own.toString),
      ("typeConstants", toJson (ci.type.getUsedConstants.toList.map Name.toString)),
      ("proofConstants", toJson (proof.map Name.toString)),
      ("localVisited", toJson (visited.toArray.filter (fun c => auditModule env c == own) |>.map Name.toString)),
      ("boundary", Json.arr entries)])
  IO.FS.writeFile "dependencies.json" (Json.arr results).pretty
