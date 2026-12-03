import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

theorem checked_unit_integral_connection :
∀ (m : Nat), MeasureTheory.IntegrableOn (fun (x : Real) => x ^ m) (Set.Icc (0 : Real) (1 : Real)) MeasureTheory.volume ∧ intervalIntegral (fun (x : Real) => x ^ m) (0 : Real) (1 : Real) MeasureTheory.volume = (1 : Real) / ((m + 1 : Nat) : Real) ∧ (0 : Real) < ((m + 1 : Nat) : Real) := by
  intro m
  refine ⟨(continuous_id.pow m).integrableOn_Icc, ?_, ?_⟩
  · simpa using (integral_pow (a := (0 : Real)) (b := (1 : Real)) (n := m))
  · positivity

#print axioms checked_unit_integral_connection
