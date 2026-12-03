import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

-- Replays the translator's already checked minimal proof; no new endpoint or proof credit.
theorem checked_zero_integral_connection :
∀ (a b : Real) (f : Real → Real),
      a < b →
      ContinuousOn f (Set.Icc a b) →
      (∀ x : Real, x ∈ Set.Icc a b → (0 : Real) ≤ f x) →
      intervalIntegral f a b MeasureTheory.volume = (0 : Real) →
      ∀ x : Real, x ∈ Set.Icc a b → f x = (0 : Real) := by
  intro a b f hab hf hn hi x hx
  apply le_antisymm _ (hn x hx)
  by_contra h
  have hp : 0 < f x := lt_of_not_ge h
  have hpos := intervalIntegral.integral_pos hab hf
    (fun y hy => hn y ⟨le_of_lt hy.1, hy.2⟩) ⟨x, hx, hp⟩
  rw [hi] at hpos
  exact (lt_irrefl (0 : Real)) hpos


#print axioms checked_zero_integral_connection
