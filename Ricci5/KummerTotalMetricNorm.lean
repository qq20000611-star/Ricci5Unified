import Ricci5.KummerTotalMetricSolution
import Ricci5.KummerTotalRm
import Ricci5.KummerIntrinsicFlow
import Ricci5.KummerFinalMeaning

/-! # Scalar and full curvature norms agree on the entire interval -/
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

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
variable [T2Space M] {D : RealTimeInterval} (S : SolutionOn (I:=𝓘₅) (M:=M) D)

def curvature (t : ℝ) (x : M) :=
  tensor04FiberNorm (S.base.metric t) x (metricRm04At (S.base.metric t) x)

theorem scalar_read (t : ℝ) (x : M) :
    LocalMetric.scalar (Intrinsic.read (S.base.metric t) x) (chartAt Space5 x x) =
      S.scalar t x := by
  have r := mem_chart_target Space5 x
  have e := Intrinsic.change (S.base.metric t) x r
  have k : Intrinsic.align (Intrinsic.align.symm (chartAt Space5 x x)) ∈
      (extChartAt 𝓘₅ x).target := by
    rw [ContinuousLinearEquiv.apply_symm_apply,Intrinsic.ext_target]
    exact r
  refine e.scalar.trans ((Intrinsic.scalar x S t k).trans ?_)
  rw [ContinuousLinearEquiv.apply_symm_apply,Intrinsic.ext_symm,
    (chartAt Space5 x).left_inv (mem_chart_source _ _)]

variable (g : ChartRicciFlow M T) (h : 0 < T)

theorem scalar (m : t ∈ Ico 0 T) (x : M) :
    (solution g h).scalar t x = g.scalar t x := by
  have e : Intrinsic.read (family g h t) x =ᶠ[𝓝 (chartAt Space5 x x)] g.metric x t :=
    ((chartAt Space5 x).open_target.eventually_mem (mem_chart_target _ _)).mono fun _ a =>
      read g h t m x a
  rw [←scalar_read]
  change LocalMetric.scalar (Intrinsic.read (family g h t) x) _ = _
  simp only [ChartRicciFlow.scalar,LocalMetric.scalar,e.eq_of_nhds,TotalPDE.ricci_germ e]

theorem curvature_eq (m : t ∈ Ico 0 T) (x : M) :
    curvature (solution g h) t x = g.riemannNorm t x :=
  (TotalRm.point (family g h t) x).symm.trans
    (LocalMetric.riemannNorm_congr (chartAt Space5 x).open_target
      (read g h t m x) (mem_chart_target Space5 x))

theorem diverges (v : Tendsto g.peak (𝓝[<] T) atTop) :
    Tendsto (fun t => sSup (range (curvature (solution g h) t))) (𝓝[<] T) atTop := by
  apply v.congr'
  filter_upwards [Ico_mem_nhdsLT h] with t m
  exact congrArg (fun F : M → ℝ => sSup (range F)) (funext (curvature_eq g h m)).symm

end Ricci5.TotalMetric
