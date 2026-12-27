import Ricci5.KummerTotalMetricPoint

/-! # Compatibility with every bundle chart, including noncentral base points -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.TotalMetric

set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 280000
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold
local notation "𝓘₅" => 𝓘(ℝ,Space5)
open Intrinsic (axis back)
variable {M : Type} [TopologicalSpace M] [ChartedSpace Space5 M] [IsManifold 𝓘₅ ∞ M]
  {T t : ℝ} {p q x : M} {z : Space5}

variable (g : ChartRicciFlow M T)

theorem entry (k : t ∈ Ico 0 T) (m : x ∈ (chartAt Space5 p).source) (i j : Index5) :
    inner g t x (back p x (axis i)) (back p x (axis j)) =
      g.metric p t (chartAt Space5 p x) i j := by
  have l := mem_chart_source Space5 x
  rw [←Intrinsic.back_change m l (axis i),←Intrinsic.back_change m l (axis j),point_form]
  rw [g.overlap p x t k x m l i j]
  let F := tangentCoordChange 𝓘₅ p x x
  rw [Intrinsic.bilinear _ _ _ (Intrinsic.expand (F (axis i))) (Intrinsic.expand (F (axis j)))]
  have w (a b : Index5) :
      Spatial.form (g.metric x t (chartAt Space5 x x)) (axis a) (axis b) =
      g.metric x t (chartAt Space5 x x) a b := Spatial.entry _ a b
  simp only [w,Intrinsic.coordinate m l]
  rfl

theorem chart_form (k : t ∈ Ico 0 T) (m : x ∈ (chartAt Space5 p).source) :
    (inner g t x).bilinearComp (back p x) (back p x) =
      Spatial.form (g.metric p t (chartAt Space5 p x)) := by
  apply Spatial.ext
  intro i
  apply Spatial.ext
  intro j
  rw [Spatial.entry]
  exact entry g k m i j

end Ricci5.TotalMetric
