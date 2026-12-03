import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

 theorem UnitIntervalPowerIntegral :
    ∀ (m : Nat),
      MeasureTheory.IntegrableOn (fun (x : Real) => x ^ m) (Set.Icc (0 : Real) (1 : Real)) MeasureTheory.volume ∧
      intervalIntegral (fun (x : Real) => x ^ m) (0 : Real) (1 : Real) MeasureTheory.volume =
        (1 : Real) / ((m + 1 : Nat) : Real) ∧
      (0 : Real) < ((m + 1 : Nat) : Real) := by
  intro m
  refine ⟨?_, ?_, ?_⟩
  · exact (continuous_id.pow m).continuousOn.integrableOn_Icc
  · simpa only [one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.cast_add,
      Nat.cast_one] using (integral_pow (a := (0 : Real)) (b := 1) (n := m))
  · exact Nat.cast_pos.mpr (Nat.succ_pos m)
