import TauCeti.Combinatorics.Young.Partitions
import Mathlib.Data.List.SignVariations
import Mathlib.Data.List.OfFn
import Mathlib.Tactic
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

namespace KempPartition

def shifted (μ : YoungDiagram) (d : Nat) (i : Fin d) : Real :=
  (μ.rowLen i.val : Real) - ((i.val + 1 : Nat) : Real)

theorem shifted_antitone (μ : YoungDiagram) (d : Nat) : Antitone (shifted μ d) := by
  intro i j hij
  have hrow : (μ.rowLen j.val : Real) ≤ (μ.rowLen i.val : Real) := by
    exact_mod_cast μ.rowLen_anti i.val j.val hij
  have hidx : (i.val : Real) ≤ (j.val : Real) := by exact_mod_cast hij
  simp only [shifted, Nat.cast_add, Nat.cast_one]
  linarith

theorem sum_rows (μ : YoungDiagram) (d : Nat) (hd : μ.colLen 0 ≤ d) :
    (∑ i : Fin d, (μ.rowLen i.val : Real)) = (μ.card : Real) := by
  have hnat : (∑ i : Fin d, μ.rowLen i.val) = μ.card := by
    rw [Fin.sum_univ_eq_sum_range]
    exact (YoungDiagram.card_eq_sum_range_rowLen μ hd).symm
  exact_mod_cast hnat

theorem shifted_sum_eq (μ ν : YoungDiagram) (d : Nat)
    (hμ : μ.colLen 0 ≤ d) (hν : ν.colLen 0 ≤ d) (hcard : μ.card = ν.card) :
    (∑ i : Fin d, shifted μ d i) = ∑ i : Fin d, shifted ν d i := by
  simp only [shifted, Finset.sum_sub_distrib, sum_rows μ d hμ, sum_rows ν d hν, hcard]

theorem shifted_injective (μ ν : YoungDiagram) (d : Nat)
    (hμ : μ.colLen 0 ≤ d) (hν : ν.colLen 0 ≤ d)
    (he : shifted μ d = shifted ν d) : μ = ν := by
  apply YoungDiagram.rowLen_injective
  funext i
  by_cases hi : i < d
  · have hs := congrFun he (⟨i, hi⟩ : Fin d)
    simp only [shifted] at hs
    exact_mod_cast (sub_left_inj.mp hs)
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (Nat.le_of_not_gt hi)),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hν.trans (Nat.le_of_not_gt hi))]

theorem two_le_length {d : Nat} (a b : Fin d → Real)
    (hab : a ≠ b) (hsum : (∑ i : Fin d, a i) = ∑ i : Fin d, b i) : 2 ≤ d := by
  by_contra hd
  have he : d = 0 ∨ d = 1 := by omega
  rcases he with rfl | rfl
  · exact hab (Subsingleton.elim a b)
  · apply hab
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa using hsum

theorem signVariations_length_bound (l : List Real) :
    l.signVariations ≤ l.length - 1 := by
  unfold List.signVariations
  apply Nat.sub_le_sub_right
  exact (List.destutter_sublist _ _).length_le.trans
    (List.filter_sublist.length_le.trans (by simp))

theorem signVariations_append_zero (l : List Real) :
    (l ++ [0]).signVariations = l.signVariations := by
  simp [List.signVariations]

theorem signVariations_endpoints {d : Nat} (f : Fin (d + 1) → Real) (hd : 2 ≤ d)
    (hzero : f 0 = 0) (hlast : f (Fin.last d) = 0) :
    (List.ofFn f).signVariations + 2 ≤ d := by
  cases d with
  | zero => omega
  | succ d =>
    rw [List.ofFn_succ_last, hlast, signVariations_append_zero, List.ofFn_succ]
    simp only [Fin.castSucc_zero, hzero, List.signVariations_zero_cons]
    have h := signVariations_length_bound (List.ofFn (fun i : Fin d => f i.succ.castSucc))
    rw [List.length_ofFn] at h
    omega

theorem rows_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)


end KempPartition

-- Conditional connection candidate: the exact native moment and actual-character
-- suppliers must compile before the endpoint obtains native proof credit.
theorem checked_kemp_connection
    (MomentSeparation : (
∀ (d : Nat) (a b : Fin d → Real),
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
  ∃ m : Nat, 2 ≤ m ∧ m ≤ s + 2 ∧ P a m ≠ P b m
))
    (FirstDifferingChargeEqualsFirstDifferingShiftedMoment : (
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
)) :
(∀ (n : Nat) (lam mu : Nat.Partition n), lam ≠ mu →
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
  bound ∧ (∀ N : Nat, rows lam ≤ N → rows mu ≤ N → bound)) := by
  classical
  intro n lam mu hne rows d s t bound
  have hrowsL : (YoungDiagram.ofPartition lam).colLen 0 ≤ d := le_max_left _ _
  have hrowsM : (YoungDiagram.ofPartition mu).colLen 0 ≤ d := le_max_right _ _
  let a : Fin d → Real := KempPartition.shifted (YoungDiagram.ofPartition lam) d
  let b : Fin d → Real := KempPartition.shifted (YoungDiagram.ofPartition mu) d
  have ha : Antitone a := KempPartition.shifted_antitone _ _
  have hb : Antitone b := KempPartition.shifted_antitone _ _
  have hab : a ≠ b := by
    intro he
    exact hne (YoungDiagram.ofPartition_injective
      (KempPartition.shifted_injective _ _ d hrowsL hrowsM he))
  have hsum : (∑ i : Fin d, a i) = ∑ i : Fin d, b i :=
    KempPartition.shifted_sum_eq _ _ d hrowsL hrowsM (by simp)
  have hd2 : 2 ≤ d := KempPartition.two_le_length a b hab hsum
  let D : Fin (d + 1) → Real := fun j =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val),
      (((YoungDiagram.ofPartition lam).rowLen i.val : Real) -
      ((YoungDiagram.ofPartition mu).rowLen i.val : Real))
  have hsc : (List.ofFn (fun j : Fin (d + 1) =>
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), a i) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), b i))).signVariations = s := by
    apply congrArg List.signVariations
    apply congrArg List.ofFn
    funext j
    dsimp [a, b, KempPartition.shifted]
    simp only [Finset.sum_sub_distrib]
    ring
  have hD0 : D 0 = 0 := by simp [D]
  have hDd : D (Fin.last d) = 0 := by
    have hf : Finset.univ.filter (fun i : Fin d => i.val < d) = Finset.univ := by
      ext i
      simp
    change (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < d),
      (((YoungDiagram.ofPartition lam).rowLen i.val : Real) -
      ((YoungDiagram.ofPartition mu).rowLen i.val : Real))) = 0
    rw [hf, Finset.sum_sub_distrib,
      KempPartition.sum_rows _ d hrowsL, KempPartition.sum_rows _ d hrowsM]
    simp
  have hs2 : s + 2 ≤ d := KempPartition.signVariations_endpoints D hd2 hD0 hDd
  have hdn : d ≤ n := by
    apply max_le
    · simpa only [YoungDiagram.card_ofPartition] using
        KempPartition.rows_le_card (YoungDiagram.ofPartition lam)
    · simpa only [YoungDiagram.card_ofPartition] using
        KempPartition.rows_le_card (YoungDiagram.ofPartition mu)
  obtain ⟨w, hw2, hws, hwne⟩ := MomentSeparation d a b ha hb hab hsum
  rw [hsc] at hws
  have hex : ∃ r : Nat, 2 ≤ r ∧ r ≤ s + 2 ∧
      (∑ i : Fin d, a i ^ r) ≠ ∑ i : Fin d, b i ^ r := ⟨w, hw2, hws, hwne⟩
  let m : Nat := Nat.find hex
  have hm2 : 2 ≤ m := (Nat.find_spec hex).1
  have hms : m ≤ s + 2 := (Nat.find_spec hex).2.1
  have hmne : (∑ i : Fin d, a i ^ m) ≠ ∑ i : Fin d, b i ^ m := (Nat.find_spec hex).2.2
  have hmn : m ≤ n := hms.trans (hs2.trans hdn)
  have hlow (r : Nat) (hr : r < m) :
      (∑ i : Fin d, a i ^ r) = ∑ i : Fin d, b i ^ r := by
    by_cases hr0 : r = 0
    · simp [hr0]
    by_cases hr1 : r = 1
    · simpa only [hr1, pow_one] using hsum
    by_contra hneq
    have hmr : m ≤ r := Nat.find_min' hex ⟨by omega, by omega, hneq⟩
    omega
  have hcharge := FirstDifferingChargeEqualsFirstDifferingShiftedMoment
    n lam mu d hrowsL hrowsM m hm2 hmn hlow hmne
  have hnecharge : t lam m ≠ t mu m := sub_ne_zero.mp hcharge.2.2
  have hbound : bound := by
    constructor
    · exact ⟨m, hm2, hms, hmn, hnecharge⟩
    · intro kdeg hkdeg hkdegn hequal hdiff
      by_contra hbad
      have hmle : m ≤ kdeg := by omega
      exact hnecharge (hequal m hm2 hmle)
  exact ⟨hbound, fun _ _ _ => hbound⟩

#print axioms checked_kemp_connection
