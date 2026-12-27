import Ricci5.KummerIntrinsicOverlap
import Ricci5.KummerSpatialFields
import DifferentialGeometry.Geometry.Metric.Construction.Existence

/-! # The coordinate flow as an inner product on each actual tangent space -/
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

def atPoint (x : M) : TangentSpace 𝓘₅ x ≃L[ℝ] Space5 :=
  (trivializationAt Space5 (TangentSpace 𝓘₅) x).continuousLinearEquivAt ℝ x
    (Intrinsic.base x (mem_chart_source Space5 x))

theorem atPoint_back (x : M) (u : Space5) : atPoint x (back x x u) = u := by
  have e : back x x = (atPoint x).symm.toContinuousLinearMap :=
    (Trivialization.symm_continuousLinearEquivAt_eq'
      (trivializationAt Space5 (TangentSpace 𝓘₅) x)
      (Intrinsic.base x (mem_chart_source Space5 x))).symm
  rw [e]
  exact (atPoint x).apply_symm_apply u

def inner (t : ℝ) (x : M) : TangentSpace 𝓘₅ x →L[ℝ] TangentSpace 𝓘₅ x →L[ℝ] ℝ :=
  (Spatial.form (g.metric x t (chartAt Space5 x x))).bilinearComp
    (atPoint x).toContinuousLinearMap (atPoint x).toContinuousLinearMap

theorem symm (k : t ∈ Ico 0 T) (x : M) (u v : TangentSpace 𝓘₅ x) :
    inner g t x u v = inner g t x v u :=
  Spatial.symm (g.positive x t k _ (mem_chart_target Space5 x)) (atPoint x u) (atPoint x v)

theorem pos (k : t ∈ Ico 0 T) (x : M) (v : TangentSpace 𝓘₅ x) (e : v ≠ 0) :
    0 < inner g t x v v :=
  Spatial.positive (g.positive x t k _ (mem_chart_target Space5 x)) (atPoint x v)
    ((map_ne_zero_iff _ (atPoint x).injective).mpr e)

theorem point_form (x : M) (u v : Space5) :
    inner g t x (back x x u) (back x x v) = Spatial.form (g.metric x t (chartAt Space5 x x)) u v := by
  change Spatial.form _ (atPoint x (back x x u)) (atPoint x (back x x v)) = _
  rw [atPoint_back,atPoint_back]

end Ricci5.TotalMetric
