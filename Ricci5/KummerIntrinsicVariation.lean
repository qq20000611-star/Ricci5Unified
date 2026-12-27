import Ricci5.KummerIntrinsicCurvature
import Ricci5.KummerIntrinsicRegular

/-! # Arbitrary preferred charts satisfy the coordinate Ricci evolution in interior time -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open Bundle Manifold
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Matrix
local notation "𝓘₅" => 𝓘(ℝ,Space5)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space5 M]
  [IsManifold 𝓘₅ ∞ M]

open DifferentialGeometry.Geometry.Connection
variable [T2Space M] {D : RealTimeInterval}
  {S : SolutionOn (I:=𝓘₅) (M:=M) D} {t : ℝ} {z x : Space5}

theorem tile_time (h : IsSolutionOn S) (d : t ∈ D.regular) (p : M)
    (i : align z ∈ (chartAt Space5 p).target) (k l : Index5) :
    HasDerivAt (fun s => tile (S.base.metric s) p z k l)
      (-2 * LocalMetric.ricci (tile (S.base.metric t) p) z k l) t := by
  have m : align z ∈ (extChartAt 𝓘₅ p).target := by rwa [ext_target]
  let y := (extChartAt 𝓘₅ p).symm (align z)
  let e (j : Index5) := chartBasisVecFiber (I:=𝓘₅) p (order j) y
  have w : y ∈ chartLeviCivitaGoodSet (I:=𝓘₅) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact (extChartAt 𝓘₅ p).map_target m
  have v : metricRicciAt (S.base.metric t) y (vec2 (e k) (e l)) =
      LocalMetric.ricci (tile (S.base.metric t) p) z k l := by
    rw [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,ricci]
    have j := ricciTensor_chartBasisVec_alpha_eq (S.base.metric t) p (order k) (order l) w
    rw [show extChartAt 𝓘₅ p y = align z from (extChartAt 𝓘₅ p).right_inv m] at j
    exact j
  rw [←v]
  exact (h.equation ⟨t,d⟩ y (e k) (e l)).hasDerivAt (D.regular_mem_nhds d)

theorem matrix_time {A : ℝ → MetricMatrix} {B : MetricMatrix}
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (-2 * B i j) t) (k l : Index5) :
    HasDerivAt (fun s => convertMat (A s) k l) (-2 * convertMat B k l) t := by
  simp only [convert_entry,Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  convert ((h i j).const_mul (J i k)).mul_const (J j l) using 1
  ring

theorem read_time (h : IsSolutionOn S) (d : t ∈ D.regular) (p : M)
    (i : x ∈ (chartAt Space5 p).target) (k l : Index5) :
    HasDerivAt (fun s => read (S.base.metric s) p x k l)
      (-2 * LocalMetric.ricci (read (S.base.metric t) p) x k l) t := by
  have q := (change (S.base.metric t) p i).ricci
  rw [J_eq] at q
  change HasDerivAt _ (-2 * LocalMetric.ricciMatrix (read (S.base.metric t) p) x k l) _
  rw [q]
  exact matrix_time (A:=fun s => tile (S.base.metric s) p (align.symm x))
    (tile_time h d p (by rwa [ContinuousLinearEquiv.apply_symm_apply])) k l

end Ricci5.Intrinsic
