import Ricci5.KummerIntrinsicVariation

/-! # Ricci tensor in the original real chart basis -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.TotalPDE

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
open Bundle Manifold
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold Matrix
open Intrinsic
local notation "𝓘₅" => 𝓘(ℝ,Space5)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space5 M]
  [IsManifold 𝓘₅ ∞ M] [T2Space M]

def expression (h : SmoothRiemannianMetric 𝓘₅ M) (p x : M) :=
  (ricciTensor (I:=𝓘₅) h x).bilinearComp (back p x) (back p x)

theorem expression_chart (h : SmoothRiemannianMetric 𝓘₅ M) (p : M) {x : M}
    (m : x ∈ (chartAt Space5 p).source) (i j : Index5) :
    LocalMetric.ricci (read h p) (chartAt Space5 p x) i j =
      expression h p x (axis i) (axis j) := by
  have r := (Intrinsic.change h p ((chartAt Space5 p).map_source m)).ricci
  rw [J_eq] at r
  change LocalMetric.ricciMatrix _ _ _ _ = _
  rw [r]
  change convertMat (LocalMetric.ricciMatrix (tile h p) _) i j = _
  rw [convert_entry,bilinear _ _ _ (in_basis (axis i)) (in_basis (axis j))]
  have k : x ∈ chartLeviCivitaGoodSet (I:=𝓘₅) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source,extChartAt_source]
    exact m
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have d := ricciTensor_chartBasisVec_alpha_eq h p (order a) (order b) k
  rw [show extChartAt 𝓘₅ p x = chartAt Space5 p x from rfl] at d
  rw [LocalMetric.ricciMatrix,Intrinsic.ricci,ContinuousLinearEquiv.apply_symm_apply,← d]
  rfl

end Ricci5.TotalPDE
