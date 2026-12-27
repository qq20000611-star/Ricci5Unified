import Ricci5.KummerTotalRmSlots
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram

/-! # The preferred-chart Riemann norm is the intrinsic curvature norm -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
noncomputable section
open Set Filter Topology
namespace Ricci5.TotalRm

open Bundle Manifold Intrinsic
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Matrix
local notation "𝓘₅" => 𝓘(ℝ,Space5)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space5 M]
  [IsManifold 𝓘₅ ∞ M]

variable [T2Space M]

set_option maxRecDepth 4096 in
/-- An arbitrary point in an arbitrary preferred chart. Both tensor slots and
inverse metric factors are reindexed by the same equivalence. -/
theorem chart (g : SmoothRiemannianMetric 𝓘₅ M) (p : M) {x : M}
    (m : x ∈ (chartAt Space5 p).source) :
    LocalMetric.riemannNorm (read g p) (chartAt Space5 p x) =
      tensor04FiberNorm g x (metricRm04At g x) := by
  rw [(Intrinsic.change g p ((chartAt Space5 p).map_source m)).riemannNorm]
  let y := align.symm (chartAt Space5 p x)
  change LocalMetric.covariantNorm 4 (tile g p y)
    (fun a => LocalMetric.lowered (tile g p) y (a 0) (a 1) (a 2) (a 3)) =
    Real.sqrt (normSq0S g x 4 (metricRm04At g x))
  have d := Intrinsic.base p m
  rw [normSq0S_eq_coord g x 4 (chartBasisFamily p d) _ (chartInvGram_inverse g p d)]
  apply congrArg Real.sqrt
  unfold coordInner0S
  apply Fintype.sum_equiv slots
  intro a
  apply Fintype.sum_equiv slots
  intro b
  simp only [y,weight g p m,component g p m,tensor0SComponent,chartBasisFamily_apply]

theorem point (g : SmoothRiemannianMetric 𝓘₅ M) (x : M) :
    LocalMetric.riemannNorm (read g x) (chartAt Space5 x x) =
      tensor04FiberNorm g x (metricRm04At g x) :=
  chart g x (mem_chart_source _ _)

theorem square (g : SmoothRiemannianMetric 𝓘₅ M) (x : M) :
    (LocalMetric.riemannNorm (read g x) (chartAt Space5 x x))^2 =
      normSq0S g x 4 (metricRm04At g x) := by
  rw [point,tensor04FiberNorm,tensor0SFiberNorm,Real.sq_sqrt (normSq0S_nonneg _ _ _ _)]

variable {D : RealTimeInterval} (S : SolutionOn (I:=𝓘₅) (M:=M) D)

theorem flow (t : ℝ) (x : M) :
    LocalMetric.riemannNorm (read (S.base.metric t) x) (chartAt Space5 x x) =
      Real.sqrt (normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x)) :=
  point (S.base.metric t) x

theorem atTop_iff {ι : Type*} {l : Filter ι} (t : ι → ℝ) (x : ι → M) :
    Tendsto (fun i => LocalMetric.riemannNorm (read (S.base.metric (t i)) (x i))
        (chartAt Space5 (x i) (x i))) l atTop ↔
      Tendsto (fun i => tensor04FiberNorm (S.base.metric (t i)) (x i)
        (metricRm04At (S.base.metric (t i)) (x i))) l atTop := by
  simp only [point]

end Ricci5.TotalRm
