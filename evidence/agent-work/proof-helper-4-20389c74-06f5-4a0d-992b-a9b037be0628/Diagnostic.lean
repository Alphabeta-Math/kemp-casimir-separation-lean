import Assembly

open scoped BigOperators
namespace KempThirdCycle

def diagnosticRows : Fin 2 → ℕ := ![2, 1]
lemma diagnosticRows_antitone : Antitone diagnosticRows := by decide

def diagnosticDiagram : YoungDiagram :=
  YoungDiagram.ofRowLensFin diagnosticRows diagnosticRows_antitone

lemma diagnostic_card : diagnosticDiagram.card = 3 := by
  simp [diagnosticDiagram, Fin.sum_univ_two, diagnosticRows]

def diagnosticPartition : Nat.Partition 3 := diagnosticDiagram.toPartition diagnostic_card

lemma diagnostic_diagram : YoungDiagram.ofPartition diagnosticPartition = diagnosticDiagram :=
  YoungDiagram.ofPartition_toPartition diagnostic_card

lemma diagnostic_parts : diagnosticPartition.parts = ({2, 1} : Multiset ℕ) := by
  change (diagnosticDiagram.rowLens : Multiset ℕ) = _
  have h : diagnosticDiagram.rowLens = [2,1] := by
    exact YoungDiagram.rowLens_ofRowLens_eq_self
      (w := List.ofFn diagnosticRows) (hw := diagnosticRows_antitone.sortedGE_ofFn)
      (by norm_num [diagnosticRows, List.ofFn_succ])
  rw [h]
  rfl

lemma diagnostic_row_zero : diagnosticDiagram.rowLen 0 = 2 :=
  YoungDiagram.rowLen_ofRowLensFin diagnosticRows diagnosticRows_antitone (0 : Fin 2)

lemma diagnostic_row_one : diagnosticDiagram.rowLen 1 = 1 :=
  YoungDiagram.rowLen_ofRowLensFin diagnosticRows diagnosticRows_antitone (1 : Fin 2)

lemma diagnostic_height : diagnosticDiagram.colLen 0 ≤ 2 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le diagnosticRows diagnosticRows_antitone

lemma diagnostic_content_square :
    (∑ c ∈ (YoungDiagram.ofPartition diagnosticPartition).cells,
      ((c.2 : ℂ) - (c.1 : ℂ))^2) = 2 := by
  rw [diagnostic_diagram, sum_cells_by_rows diagnosticDiagram 2 diagnostic_height]
  norm_num [Finset.sum_range_succ, diagnostic_row_zero, diagnostic_row_one]

/-- The actual class-sum trace/dimension ratio, obtained directly from the
registered bead-normalization theorem, independently of the conditional assembly. -/
lemma diagnostic_eigenvalue :
    LinearMap.trace ℂ (TauCeti.spechtModuleℂ diagnosticPartition)
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ.cycleType = {3}),
        (TauCeti.spechtModuleℂ diagnosticPartition).ρ σ) /
        (Module.finrank ℂ (TauCeti.spechtModuleℂ diagnosticPartition) : ℂ) = -1 := by
  classical
  have hd : (YoungDiagram.ofPartition diagnosticPartition).colLen 0 ≤ 2 := by
    rw [diagnostic_diagram]
    exact diagnostic_height
  have h := KempFrobenius.singleCycle_bead_normalization diagnosticPartition hd
    (show 2 ≤ 3 by decide) (show 3 ≤ 3 by decide)
  dsimp only at h
  rw [diagnostic_diagram] at h
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hbead : (∑ i : Fin 2,
      (∏ h ∈ Finset.range 3, ((diagnosticDiagram.betaNumber 2 i : ℂ)-(h : ℂ))) *
      ∏ j ∈ Finset.univ.erase i,
        (((diagnosticDiagram.rowLen i : ℂ)-((i.val+1 : ℕ) : ℂ)) -
          ((diagnosticDiagram.rowLen j : ℂ)-((j.val+1 : ℕ) : ℂ)) - 3) /
        (((diagnosticDiagram.rowLen i : ℂ)-((i.val+1 : ℕ) : ℂ)) -
          ((diagnosticDiagram.rowLen j : ℂ)-((j.val+1 : ℕ) : ℂ)))) = -3 := by
    rw [Fin.sum_univ_two, he0, he1]
    norm_num [YoungDiagram.betaNumber, diagnostic_row_zero, diagnostic_row_one,
      Finset.prod_range_succ]
  simp only [Nat.cast_ofNat] at h
  rw [hbead] at h
  linear_combination (1/3 : ℂ) * h

end KempThirdCycle
#print axioms KempThirdCycle.diagnostic_parts
#print axioms KempThirdCycle.diagnostic_content_square
#print axioms KempThirdCycle.diagnostic_eigenvalue
