import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

def ReviewedEndpoint : Prop :=
∀ (a b : Real) (f : Real → Real),
      a < b →
      ContinuousOn f (Set.Icc a b) →
      (∀ x : Real, x ∈ Set.Icc a b → (0 : Real) ≤ f x) →
      intervalIntegral f a b MeasureTheory.volume = (0 : Real) →
      ∀ x : Real, x ∈ Set.Icc a b → f x = (0 : Real)

#check ReviewedEndpoint
#print ReviewedEndpoint
