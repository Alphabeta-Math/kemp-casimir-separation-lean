import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

def endpointUnderReview : Prop :=
  ∀ (m : Nat), MeasureTheory.IntegrableOn (fun (x : Real) => x ^ m) (Set.Icc (0 : Real) (1 : Real)) MeasureTheory.volume ∧ intervalIntegral (fun (x : Real) => x ^ m) (0 : Real) (1 : Real) MeasureTheory.volume = (1 : Real) / ((m + 1 : Nat) : Real) ∧ (0 : Real) < ((m + 1 : Nat) : Real)

#check endpointUnderReview
#print intervalIntegral
#print MeasureTheory.IntegrableOn
