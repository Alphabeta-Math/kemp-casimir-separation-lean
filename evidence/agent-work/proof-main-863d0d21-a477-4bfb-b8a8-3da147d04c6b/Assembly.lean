import Support

open scoped BigOperators

namespace KempThirdCycle

/-- Multiplication by the falling unit only needs the coefficients 2, 3, 4. -/
lemma fallingUnit_coeff_four (Q : PowerSeries ℂ) :
    PowerSeries.coeff 4 (fallingUnit * Q) =
      PowerSeries.coeff 4 Q - 3 * PowerSeries.coeff 3 Q +
        2 * PowerSeries.coeff 2 Q := by
  unfold fallingUnit
  rw [add_mul, sub_mul, one_mul]
  simp only [map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_succ_X_mul,
    show (4 : ℕ) = 2 + 2 from rfl, PowerSeries.coeff_X_pow_mul]

/-- Pointwise symbolic row algebra; all subtraction is in ℂ. -/
lemma coefficient_row_algebra (L r : ℂ) : (
    let a := L-r-1;
    let b := 2-r;
    -3*L*(a^2+a*b+b^2) - 3*(-3*L*(a+b)) + 2*(-3*L) - (9/2 : ℂ)*L^2 =
      -3*a^3 - (9/2 : ℂ)*a^2 - 6*a +
        (9/2 : ℂ)*(r+1)^2 - 3*(r+1)^3 - 6*(r+1)) := by
  dsimp only
  ring

lemma threeRowCoefficient_expansion (μ : YoungDiagram) (d : ℕ) (N : ℂ) :
    threeRowCoefficient μ d N =
      (∑ r ∈ Finset.range d,
        let a : ℂ := (μ.rowLen r : ℂ) - (r : ℂ) - 1;
        -3*a^3 - (9/2 : ℂ)*a^2 - 6*a +
          (9/2 : ℂ)*((r : ℂ)+1)^2 - 3*((r : ℂ)+1)^3 - 6*((r : ℂ)+1)) +
      (9/2 : ℂ)*N^2 := by
  dsimp only [threeRowCoefficient]
  apply congrArg (fun x : ℂ => x + (9/2 : ℂ)*N^2)
  apply Finset.sum_congr rfl
  intro r _
  push_cast
  ring

/-- Assembly of the prospective row-product coefficients. These are ordinary
hypotheses, not axioms or the final unconditional article endpoint. -/
lemma coefficient_assembly {n : ℕ} (lam : n.Partition) (d : ℕ)
    (hd : (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (_hc0 : PowerSeries.coeff 0 (rowUnitProduct (YoungDiagram.ofPartition lam) d) = 1)
    (_hc1 : PowerSeries.coeff 1 (rowUnitProduct (YoungDiagram.ofPartition lam) d) = 0)
    (hc2 : PowerSeries.coeff 2 (rowUnitProduct (YoungDiagram.ofPartition lam) d) =
      -3 * (n : ℂ))
    (hc3 : PowerSeries.coeff 3 (rowUnitProduct (YoungDiagram.ofPartition lam) d) =
      ∑ r : Fin d, -3 * ((YoungDiagram.ofPartition lam).rowLen r : ℂ) *
        ((((YoungDiagram.ofPartition lam).rowLen r : ℂ) - (r.val : ℂ) - 1) +
          (2 - (r.val : ℂ))))
    (hc4 : PowerSeries.coeff 4 (rowUnitProduct (YoungDiagram.ofPartition lam) d) =
      (∑ r : Fin d, -3 * ((YoungDiagram.ofPartition lam).rowLen r : ℂ) *
        ((((YoungDiagram.ofPartition lam).rowLen r : ℂ) - (r.val : ℂ) - 1)^2 +
          (((YoungDiagram.ofPartition lam).rowLen r : ℂ) - (r.val : ℂ) - 1) *
            (2 - (r.val : ℂ)) + (2 - (r.val : ℂ))^2)) +
      (9/2 : ℂ) * ((n : ℂ)^2 -
        ∑ r : Fin d, ((YoungDiagram.ofPartition lam).rowLen r : ℂ)^2)) :
    PowerSeries.coeff 4 (fallingUnit * rowUnitProduct (YoungDiagram.ofPartition lam) d) =
      threeRowCoefficient (YoungDiagram.ofPartition lam) d (n : ℂ) := by
  rw [fallingUnit_coeff_four, hc2, hc3, hc4]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => -3 * ((YoungDiagram.ofPartition lam).rowLen r : ℂ) *
    ((((YoungDiagram.ofPartition lam).rowLen r : ℂ) - (r : ℂ) - 1)^2 +
    (((YoungDiagram.ofPartition lam).rowLen r : ℂ) - (r : ℂ) - 1) * (2 - (r : ℂ)) + (2 - (r : ℂ))^2)),
    Fin.sum_univ_eq_sum_range (fun r : ℕ => ((YoungDiagram.ofPartition lam).rowLen r : ℂ)^2),
    Fin.sum_univ_eq_sum_range (fun r : ℕ => -3 * ((YoungDiagram.ofPartition lam).rowLen r : ℂ) *
    ((((YoungDiagram.ofPartition lam).rowLen r : ℂ) - (r : ℂ) - 1) + (2 - (r : ℂ))))]
  have hsize := sum_row_lengths lam d hd
  let μ := YoungDiagram.ofPartition lam
  let L : ℕ → ℂ := fun r => (μ.rowLen r : ℂ)
  let a : ℕ → ℂ := fun r => L r - (r : ℂ) - 1
  let b : ℕ → ℂ := fun r => 2 - (r : ℂ)
  change (∑ r ∈ Finset.range d, -3*L r*((a r)^2+a r*b r+(b r)^2)) +
    (9/2 : ℂ)*((n : ℂ)^2-∑ r ∈ Finset.range d, (L r)^2) -
    3*(∑ r ∈ Finset.range d, -3*L r*(a r+b r)) + 2*(-3*(n : ℂ)) = _
  have hrow : (∑ r ∈ Finset.range d,
      (-3*L r*((a r)^2+a r*b r+(b r)^2) - 3*(-3*L r*(a r+b r)) +
        2*(-3*L r) - (9/2 : ℂ)*(L r)^2)) =
      ∑ r ∈ Finset.range d,
        (-3*(a r)^3 - (9/2 : ℂ)*(a r)^2 - 6*a r +
          (9/2 : ℂ)*((r : ℂ)+1)^2 - 3*((r : ℂ)+1)^3 - 6*((r : ℂ)+1)) := by
    apply Finset.sum_congr rfl
    intro r _
    exact coefficient_row_algebra (L r) (r : ℂ)
  have htotal : (∑ r ∈ Finset.range d, L r) = (n : ℂ) := hsize
  rw [threeRowCoefficient_expansion]
  change _ = (∑ r ∈ Finset.range d,
    (-3*(a r)^3 - (9/2 : ℂ)*(a r)^2 - 6*a r +
      (9/2 : ℂ)*((r : ℂ)+1)^2 - 3*((r : ℂ)+1)^3 - 6*((r : ℂ)+1))) +
      (9/2 : ℂ)*(n : ℂ)^2
  rw [← hrow]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [htotal]
  ring

end KempThirdCycle

#print axioms KempThirdCycle.fallingUnit_coeff_four
#print axioms KempThirdCycle.coefficient_row_algebra
#print axioms KempThirdCycle.coefficient_assembly
