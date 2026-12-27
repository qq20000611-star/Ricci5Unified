import Ricci5.KummerTotalMetricMatrix
import Ricci5.KummerTotalMetricBundle

/-! # Joint smoothness of the positive tensor on the space-time bundle -/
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

open Kummer.Residual (Form)

def sectionOf (u : ℝ × M) :
    TotalSpace (Form Space5) (fun y : M => TangentSpace 𝓘₅ y →L[ℝ] TangentSpace 𝓘₅ y →L[ℝ] ℝ) :=
  ⟨u.2,inner g u.1 u.2⟩

theorem joint :
    ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘₅) ((𝓘₅).prod 𝓘(ℝ,Form Space5)) ∞ (sectionOf g)
      (Ico 0 T ×ˢ (univ : Set M)) := by
  intro u k
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_snd,?_⟩
  have c := mem_chart_source Space5 u.2
  have h : Ico 0 T ×ˢ (chartAt Space5 u.2).source ∈
      𝓝[Ico 0 T ×ˢ (univ : Set M)] u := by
    have m : (univ : Set ℝ) ×ˢ (chartAt Space5 u.2).source ∈ 𝓝 u :=
      (isOpen_univ.prod (chartAt Space5 u.2).open_source).mem_nhds ⟨mem_univ _,c⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds m] with y v w
    exact ⟨v.1,w.2⟩
  have a := ((local_form g u.2) u ⟨k.1,c⟩).mono_of_mem_nhdsWithin h
  apply a.congr_of_eventuallyEq
  · filter_upwards [h] with y v
    exact coordinates g v.1 v.2
  exact coordinates g k.1 c

end Ricci5.TotalMetric
