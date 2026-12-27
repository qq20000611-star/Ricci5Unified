import Ricci5.KummerIntrinsicMatrix

/-! # Reading the actual metric in the preferred coordinates -/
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

def read (x : Space5) : MetricMatrix :=
  convertMat (tile g p (align.symm x))

def back (p y : M) : Space5 →L[ℝ] TangentSpace 𝓘₅ y :=
  (trivializationAt Space5 (TangentSpace 𝓘₅) p).symmL ℝ y

def form (y : M) : Space5 →L[ℝ] Space5 →L[ℝ] ℝ :=
  (g.inner y).bilinearComp (back p y) (back p y)

omit [IsManifold 𝓘₅ ∞ M] in
theorem ext_symm (x : Space5) :
    (extChartAt 𝓘₅ p).symm x = (chartAt Space5 p).symm x := rfl

omit [IsManifold 𝓘₅ ∞ M] in
theorem ext_target : (extChartAt 𝓘₅ p).target = (chartAt Space5 p).target := by
  ext x
  simp [extChartAt]

theorem read_eq (x : Space5) (i j : Index5) :
    read g p x i j =
      form g p ((chartAt Space5 p).symm x) (axis i) (axis j) := by
  rw [read,convert_entry,bilinear _ _ _ (in_basis (axis i)) (in_basis (axis j))]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [tile,Matrix.of_apply,ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem base {y : M} (h : y ∈ (chartAt Space5 p).source) :
    y ∈ (trivializationAt Space5 (TangentSpace 𝓘₅) p).baseSet := by
  rw [trivializationAt_baseSet_eq_chartAt_source]
  exact h

theorem tile_pos {z : Space5} (h : align z ∈ (chartAt Space5 p).target) :
    (tile g p z).PosDef := by
  exact (chartGramMatrix_posDef g p (base p ((chartAt Space5 p).map_target h))).submatrix
    order.injective

theorem read_pos {x : Space5} (h : x ∈ (chartAt Space5 p).target) : (read g p x).PosDef :=
  convert_pos (tile_pos g p (by rwa [ContinuousLinearEquiv.apply_symm_apply]))

end Ricci5.Intrinsic
