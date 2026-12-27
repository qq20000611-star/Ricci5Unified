import Ricci5.KummerIntrinsicTile

/-! # Matching the curvature tensor, Ricci contraction and scalar in the nonstandard frame -/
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

variable (g : SmoothRiemannianMetric 𝓘₅ M) (p : M)

theorem gamma_rev (k i j : Index5) :
    (fun z => LocalMetric.christoffel (tile g p) z k i j) =
      chartChristoffel g p (order j) (order i) (order k) ∘ align :=
  funext fun z => (gamma g p z k i j).trans (chartChristoffel_symm _ _ _ _ _ _)

theorem curvature (z : Space5) (l k i j : Index5) :
    LocalMetric.riemann (tile g p) z l k i j =
      chartRiemannTensor g p (order k) (order i) (order j) (order l) (align z) := by
  rw [LocalMetric.riemann,chartRiemannTensor,gamma_rev,gamma_rev,along,along,
    ←Equiv.sum_comp order]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [gamma,gamma,gamma,gamma,
    chartChristoffel_symm g p (order j) (order k),
    chartChristoffel_symm g p (order i) (order k)]
  ring

theorem ricci (z : Space5) (i j : Index5) :
    LocalMetric.ricci (tile g p) z i j = chartRicciTensor g p (order i) (order j) (align z) := by
  rw [LocalMetric.ricci,chartRicciTensor,←Equiv.sum_comp order]
  exact Finset.sum_congr rfl fun k _ => curvature _ _ _ _ _ _ _

theorem scalar [T2Space M] {D : RealTimeInterval} (S : SolutionOn (I:=𝓘₅) (M:=M) D)
    (t : ℝ) {z : Space5} (i : align z ∈ (extChartAt 𝓘₅ p).target) :
    LocalMetric.scalar (tile (S.base.metric t) p) z =
      S.scalar t ((extChartAt 𝓘₅ p).symm (align z)) := by
  rw [LocalMetric.scalar,S.scalar_chartTrace_eq t p i,←Equiv.sum_comp order]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Equiv.sum_comp order]
  apply Finset.sum_congr rfl
  intro k _
  rw [tile_inverse,ricci]
  rfl

end Ricci5.Intrinsic
