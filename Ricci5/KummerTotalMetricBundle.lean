import Ricci5.KummerTotalMetricLocal

/-! # Recovering every local representative in the bundle of bilinear forms -/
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

theorem coordinates (k : t ∈ Ico 0 T) (m : x ∈ (chartAt Space5 p).source) :
    ContinuousLinearMap.inCoordinates Space5 (TangentSpace 𝓘₅)
      (Space5 →L[ℝ] ℝ) (fun y : M => TangentSpace 𝓘₅ y →L[ℝ] ℝ)
      p x p x (inner g t x) = Spatial.form (g.metric p t (chartAt Space5 p x)) := by
  have h := Intrinsic.base p m
  have l : x ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := Set.mem_univ _
  rw [←chart_form g k m]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [inCoordinates_apply_eq₂ (𝕜:=ℝ)
      (F₁:=Space5) (F₂:=Space5) (F₃:=ℝ) (E₁:=TangentSpace 𝓘₅)
      (E₂:=TangentSpace 𝓘₅) (E₃:=Bundle.Trivial M ℝ)
      (x₀:=p) (x:=x) (ϕ:=inner g t x) (v:=v) (w:=w) h h l,
    (trivializationAt ℝ (Bundle.Trivial M ℝ) p).coe_linearMapAt_of_mem l]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',Bundle.Trivial.trivialization_apply]
  rw [←Trivialization.symmL_apply (R:=ℝ) _ h v,←Trivialization.symmL_apply (R:=ℝ) _ h w]
  rfl

end Ricci5.TotalMetric
