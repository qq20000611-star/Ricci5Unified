import Ricci5.KummerTangentFrames

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Scalar germs in the holomorphic coordinate charts of the Kummer surface. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm

def inCoordinates {y : Resolved} (F : SurfaceFrame y) (Φ : Resolved → ℝ) := Φ ∘ F.chart.symm

theorem frame_parameter_mem_target {y : Resolved} (F : SurfaceFrame y) : F.parameter.val∈F.chart.target :=
  F.value ▸ F.chart.map_source F.in_source

theorem frame_inverse_parameter {y : Resolved} (F : SurfaceFrame y) : F.chart.symm F.parameter.val=y := by
  rw [← F.value,F.chart.left_inv F.in_source]

theorem change_coordinates {y : Resolved} (F G : SurfaceFrame y) (Φ : Resolved → ℝ) :
    inCoordinates F Φ =ᶠ[𝓝 F.parameter.val] (inCoordinates G Φ) ∘ (G.chart ∘ F.chart.symm) := by
  have ht := F.chart.symm.continuousAt (frame_parameter_mem_target F)
  have hg : F.chart.symm F.parameter.val∈G.chart.source := by rw [frame_inverse_parameter F]; exact G.in_source
  filter_upwards [ht.preimage_mem_nhds (G.chart.open_source.mem_nhds hg)] with u hu
  simp only [inCoordinates,comp_apply,G.chart.left_inv hu]

theorem chart_change_hol {y : Resolved} (F G : SurfaceFrame y) :
    ContDiffAt ℂ ⊤ (G.chart ∘ F.chart.symm) F.parameter.val :=
  atlas_change_analytic F.mem_atlas G.mem_atlas (frame_parameter_mem_target F) (by rw [frame_inverse_parameter F]; exact G.in_source)

theorem transition_value {y : Resolved} (F G : SurfaceFrame y) :
    (G.chart ∘ F.chart.symm) F.parameter.val=G.parameter.val := by
  rw [comp_apply,frame_inverse_parameter F,G.value]

end Ricci5.Kummer.RadialHodge
