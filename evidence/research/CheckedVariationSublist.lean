import Mathlib.Data.List.SignVariations

open SignType

namespace KempDraft

/-- Removing entries cannot increase zero-omitting sign variations. -/
theorem signVariations_sublist {α : Type*} [Zero α] [LinearOrder α]
    {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) : l₁.signVariations ≤ l₂.signVariations := by
  have hf : List.Sublist ((l₁.map sign).filter (· ≠ 0)) ((l₂.map sign).filter (· ≠ 0)) :=
    (h.map sign).filter _
  have hd : List.Sublist (((l₁.map sign).filter (· ≠ 0)).destutter (· ≠ ·))
      ((l₂.map sign).filter (· ≠ 0)) :=
    (List.destutter_sublist (· ≠ ·) _).trans hf
  have hc : (((l₁.map sign).filter (· ≠ 0)).destutter (· ≠ ·)).IsChain (· ≠ ·) :=
    List.isChain_destutter (· ≠ ·) _
  exact Nat.sub_le_sub_right (List.IsChain.length_le_length_destutter_ne hd hc) 1

#print axioms signVariations_sublist
end KempDraft
