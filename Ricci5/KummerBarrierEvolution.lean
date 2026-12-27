import Ricci5.KummerBarrierLaplacian
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation

/-! # The actual scalar equation and comparison at the minimum of a smooth Ricci flow -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 220000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Barrier

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T t C K : ℝ} {D : RealTimeInterval} {x : M} {f : M → ℝ}
  {G : MetricConnectionFamily (I:=I) (M:=M) ℝ}

variable [CompleteSpace E] {p : 0 < T}
  {S : SolutionOn (I:=I) (M:=M) (.closedOpen 0 T p)}

theorem scalar_time (h : IsSolutionOn S) (i : t ∈ Ioo 0 T) (x : M) :
    HasDerivAt (fun s => S.scalar s x)
      (laplacianAt (flowG S) t (S.scalar t) x + 2*ricciNorm S t x) t := by
  have d := scalar_curvature_evolution S h ⟨t,i⟩ x
  exact d.hasDerivAt ((RealTimeInterval.closedOpen 0 T p).regular_mem_nhds i)

omit [I.Boundaryless] in
theorem scalar_space (S : SolutionOn (I:=I) (M:=M) D) (t : ℝ) :
    ContMDiff I 𝓘(ℝ) 2 (S.scalar t) :=
  (metricScalar_smooth (S.base.metric t)).of_le (by simp)

theorem lower (h : IsSolutionOn S) : Rate T (fun t x => -S.scalar t x) 0 := by
  have w : Joint T S.scalar := h.scalarCont
  refine ⟨w.neg,?_⟩
  intro t i x m
  refine ⟨_,?_,(scalar_time h i x).neg⟩
  have u := negative (G:=flowG S) (t:=t) (scalar_space S t) m
  have k : 0 ≤ ricciNorm S t x := normSq0S_nonneg _ _ _ _
  linarith

end Ricci5.Barrier
