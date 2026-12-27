import Ricci5.KummerIntrinsicLocation
import Ricci5.KummerIntrinsicBounds

/-! # Bounded scalar curvature and a singular time from moving weighted charts -/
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

variable [T2Space M] [CompactSpace M] {T C K : ℝ} {p : 0 < T}
  {S : SolutionOn (I:=𝓘₅) (M:=M) (.closedOpen 0 T p)}
  {w : ℝ → M → ℝ}

open LocalMetric

theorem conclude (h : IsSolutionOn S) (v : Barrier.Potential S w C K)
    {A : ℝ → MetricField} {x : ℝ → Space5} {a : ℝ → ℝ} {y : ℝ → M}
    {F : ℝ → Space5 → Space5} (c : Bounds T A x a)
    (iso : ∀ᶠ t in 𝓝[<] T, Low (A t) (read (S.base.metric t) (y t)) (F t) (x t))
    (base : ∀ᶠ t in 𝓝[<] T, F t (x t) = chartAt Space5 (y t) (y t))
    (jet : ∀ᶠ t in 𝓝[<] T, Tangential (A t) (x t 0) (tailCov (x t))) :
    FiniteMaximalBoundedScalarOn M := by
  apply close (y:=y) h v (c.probe (H:=fun t => read (S.base.metric t) (y t)) iso)
  filter_upwards [iso,base,jet] with t l d u
  rw [← d]
  exact l.located u

end Ricci5.Intrinsic
