import Ricci5.KummerIntrinsicRead

/-! # The tangent transition from trivializations is the chart-change Jacobian -/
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

variable {p q y : M}

theorem transition (hp : y ∈ (chartAt Space5 p).source)
    (hq : y ∈ (chartAt Space5 q).source) :
    HasFDerivAt (chartChange p q) (tangentCoordChange 𝓘₅ p q y) (chartAt Space5 p y) := by
  have m : y ∈ (extChartAt 𝓘₅ p).source ∩ (extChartAt 𝓘₅ q).source :=
    by simp only [extChartAt_source]; exact ⟨hp,hq⟩
  exact (hasFDerivWithinAt_tangentCoordChange m).hasFDerivAt (by simp)

theorem coordinate (hp : y ∈ (chartAt Space5 p).source)
    (hq : y ∈ (chartAt Space5 q).source) (i k : Index5) :
    LocalMetric.partialDeriv (fun z => chartChange p q z k) i (chartAt Space5 p y) =
      tangentCoordChange 𝓘₅ p q y (axis i) k := by
  have e := (hasFDerivAt_apply (𝕜:=ℝ) k (chartChange p q (chartAt Space5 p y))).comp _
    (transition hp hq)
  exact congrArg (fun L : Space5 →L[ℝ] ℝ => L (axis i)) e.fderiv

theorem back_change (hp : y ∈ (chartAt Space5 p).source)
    (hq : y ∈ (chartAt Space5 q).source) (v : Space5) :
    back q y (tangentCoordChange 𝓘₅ p q y v) = back p y v := by
  rw [back,back,TangentBundle.symmL_trivializationAt_eq_core hq,
    TangentBundle.symmL_trivializationAt_eq_core hp]
  exact tangentCoordChange_comp (I:=𝓘₅) (w:=p) (x:=q) (y:=y) (z:=y)
    (by simp only [extChartAt_source]; exact ⟨⟨hp,hq⟩,mem_chart_source Space5 y⟩)

theorem overlap (g : SmoothRiemannianMetric 𝓘₅ M)
    (hp : y ∈ (chartAt Space5 p).source) (hq : y ∈ (chartAt Space5 q).source)
    (i j : Index5) :
    read g p (chartAt Space5 p y) i j =
      ∑ k, ∑ l,
        LocalMetric.partialDeriv (fun z => chartChange p q z k) i (chartAt Space5 p y) *
        read g q (chartAt Space5 q y) k l *
        LocalMetric.partialDeriv (fun z => chartChange p q z l) j (chartAt Space5 p y) := by
  let L := tangentCoordChange 𝓘₅ p q y
  simp only [coordinate hp hq,read_eq,(chartAt Space5 p).left_inv hp,
    (chartAt Space5 q).left_inv hq]
  rw [←bilinear (form g q y) _ _ (expand (L (axis i))) (expand (L (axis j)))]
  change g.inner y (back p y _) (back p y _) = g.inner y (back q y (L _)) (back q y (L _))
  rw [back_change hp hq,back_change hp hq]

end Ricci5.Intrinsic
