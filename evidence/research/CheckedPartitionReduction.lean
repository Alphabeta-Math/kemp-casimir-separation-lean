import TauCeti.Combinatorics.Young.Partitions
import Mathlib.Data.List.SignVariations
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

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

#print axioms shifted_antitone
#print axioms shifted_injective
#print axioms shifted_sum_eq
#print axioms signVariations_endpoints
#print axioms rows_le_card

end KempPartition
