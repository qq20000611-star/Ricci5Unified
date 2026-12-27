import Ricci5.KummerIntrinsicAxes

/-! # Coefficients in the distinguished frame and their Christoffel symbols -/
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

/-- The affine coordinate in this chart is align.symm of the preferred chart. -/
def tile (z : Space5) : MetricMatrix :=
  Matrix.of fun i j => chartGramOnE g p (order i) (order j) (align z)

theorem tile_gram (z : Space5) : tile g p z =
    Matrix.reindex order.symm order.symm
      (chartGramMatrix g p ((extChartAt 𝓘₅ p).symm (align z))) := rfl

theorem tile_inverse (z : Space5) (i j : Index5) :
    (tile g p z)⁻¹ i j =
      chartInvGramMatrix g p ((extChartAt 𝓘₅ p).symm (align z)) (order i) (order j) := by
  rw [tile_gram,Matrix.inv_reindex]
  rfl

theorem component (i j : Index5) :
    (fun z => tile g p z i j) = chartGramOnE g p (order i) (order j) ∘ align := rfl

theorem reverse (i j : Index5) :
    (fun z => tile g p z i j) = chartGramOnE g p (order j) (order i) ∘ align :=
  funext fun _ => chartGramOnE_symm _ _ _ _ _

theorem gamma (z : Space5) (k i j : Index5) :
    LocalMetric.christoffel (tile g p) z k i j =
      chartChristoffel g p (order i) (order j) (order k) (align z) := by
  rw [LocalMetric.christoffel,chartChristoffel,←Equiv.sum_comp order]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [tile_inverse,reverse g p j l,reverse g p i l,component g p i j,along,along,along]

end Ricci5.Intrinsic
