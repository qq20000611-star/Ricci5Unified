import Ricci5.FibreDiagonalChart

/-! Covariant derivatives in the anisotropic resolution chart.
The inverse factors of the contracted indices cancel exactly. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice.DiagonalChart
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ} {w : CoordinateSpace d} {a : ℝ}

variable (hw : ∀ i, w i ≠ 0) (ha : 0<a)
  (m : CoordinateSpace d → CoordinateMatrix d) (b : CoordinateSpace d → CoordinateSpace d)
include hw ha

theorem connection (x : CoordinateSpace d) (k i j : Fin d) :
    Γ (metric w a m) x k i j =
      (w i*w j/w k) * Γ m (point w x) k i j := by
  simp only [christoffel,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [inv_metric hw ha]
  simp only [metric,congruence,Matrix.of_apply,partial_scale]
  rw [directional hw (fun y => m y j l),directional hw (fun y => m y i l),
    directional hw (fun y => m y i j)]
  field_simp [hw,ha.ne']

theorem first (c : ℝ) (x : CoordinateSpace d) (i j : Fin d) :
    gradOne (metric w a m) (form w c b) x i j =
      (c*w i*w j) * gradOne m b (point w x) i j := by
  unfold gradOne connOne form
  rw [partial_scale,directional hw (fun y => b y j),mul_sub,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro k _
    rw [connection hw ha]
    field_simp [hw]

theorem second (c : ℝ) (x : CoordinateSpace d) (i j k : Fin d) :
    nablaTensor (metric w a m) (gradOne (metric w a m) (form w c b)) x i j k =
      (c*w i*w j*w k) * nablaTensor m (gradOne m b) (point w x) i j k := by
  simp only [nablaTensor,first hw ha,connection hw ha,partial_scale,mul_sub,Finset.mul_sum]
  rw [directional hw (fun y => gradOne m b y j k)]
  congr 1
  · congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro l _
      field_simp [hw]
  · apply Finset.sum_congr rfl
    intro l _
    field_simp [hw]

theorem rough (c : ℝ) (x : CoordinateSpace d) :
    roughOne (metric w a m) (form w c b) x = form w (c*a^2) (roughOne m b) x := by
  funext j
  change _ = (c*a^2*w j) * roughOne m b (point w x) j
  simp only [roughOne,second hw ha,inv_metric hw ha,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  field_simp [hw]

end Ricci5.LocalMetric.ShiftedSlice.DiagonalChart
