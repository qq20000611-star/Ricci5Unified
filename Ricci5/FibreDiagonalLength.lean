import Ricci5.FibreDiagonalRough
import Ricci5.FibreCometricPair

/-! Physical lengths under a diagonal change of coordinates and
normalisation by the cap scale. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice.DiagonalChart
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ} {w : CoordinateSpace d} {a : ℝ}

variable (hw : ∀ i, w i ≠ 0) (ha : 0<a)
  (m : CoordinateSpace d → CoordinateMatrix d) (b : CoordinateSpace d → CoordinateSpace d)
include hw ha

theorem length {c : ℝ} (hc : 0≤c) (x : CoordinateSpace d) :
    Dilation.dualLength (metric w a m x) (form w c b x) =
      (c*a) * Dilation.dualLength (m (point w x)) (b (point w x)) := by
  simp only [Dilation.dualLength,← Bochner.contract_dot]
  rw [← Real.sqrt_sq (mul_nonneg hc ha.le),← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [Bochner.contract,inv_metric hw ha,form,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  field_simp [hw]

theorem normalized (ν : ℝ) (x : CoordinateSpace d) :
    Dilation.dualLength (metric w a m x) (form w (a^(ν-1)) b x) =
      a^ν * Dilation.dualLength (m (point w x)) (b (point w x)) ∧
    Dilation.dualLength (metric w a m x) (roughOne (metric w a m) (form w (a^(ν-1)) b) x) =
      a^(ν+2) * Dilation.dualLength (m (point w x)) (roughOne m b (point w x)) := by
  have hc := (Real.rpow_pos_of_pos ha (ν-1)).le
  have e : a^(ν-1)*a = a^ν := by rw [← Real.rpow_add_one ha.ne',sub_add_cancel]
  constructor
  · rw [length hw ha m b hc,e]
  · rw [rough hw ha,length hw ha m (roughOne m b) (mul_nonneg hc (sq_nonneg a)),
      mul_right_comm (a^(ν-1)),e,Real.rpow_add ha,Real.rpow_two]

end Ricci5.LocalMetric.ShiftedSlice.DiagonalChart
