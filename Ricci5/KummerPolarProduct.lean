import Ricci5.KummerPolarJacobian
import Ricci5.KummerEulerRestrict

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Pass from four real axes to the radial product with the Euler box. The closed and half-open conventions have identical integrals. -/
noncomputable section
open Set Function Matrix Filter Topology
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric EguchiHanson EguchiHanson.AngularForms RealCoordinates Forms
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false


open MeasureTheory Real

def unpack3 : (Fin 3 → ℝ) ≃ᵐ Link.Angle :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

def splitEuler : Space4 ≃ᵐ ℝ × Link.Angle :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr unpack3)

theorem unpack3_volume : MeasurePreserving unpack3 volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

theorem split_volume : MeasurePreserving splitEuler volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod unpack3_volume).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)

theorem split_coords (r : ℝ) (z : Link.Angle) :
    splitEuler.symm (r,z) = coords r z := by
  apply splitEuler.injective
  rw [MeasurableEquiv.apply_symm_apply]
  rfl

def openAngles := Ioo (0:ℝ) π ×ˢ turns ×ˢ turns

theorem openAngles_volume : volume.restrict openAngles = volume.restrict Link.box := by
  have h : volume.restrict turns = volume.restrict Link.az := Measure.restrict_congr_set Ioc_ae_eq_Icc
  have g : volume.restrict (Ioo (0:ℝ) π) = volume.restrict Link.polar :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have k : volume.restrict (turns ×ˢ turns) = volume.restrict (Link.az ×ˢ Link.az) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.prod_restrict,h]
  rw [openAngles,Link.box,Measure.volume_eq_prod,← Measure.prod_restrict,
    ← Measure.prod_restrict,g,k]

theorem split_preimage (a S : ℝ) :
    splitEuler.symm ⁻¹' polarCell a S = radiiCell a S ×ˢ openAngles := by
  ext ⟨r,z⟩
  rw [mem_preimage,split_coords]
  rfl

theorem split_restrict (a S : ℝ) : MeasurePreserving splitEuler.symm
    ((volume.restrict (radiiCell a S)).prod (volume.restrict Link.box))
    (volume.restrict (polarCell a S)) := by
  have h := (split_volume.symm splitEuler).restrict_preimage (polarCell_meas a S)
  rw [split_preimage,Measure.volume_eq_prod ℝ Link.Angle,←Measure.prod_restrict,
    openAngles_volume] at h
  exact h

def polarSlice (a : ℝ) (g : C2 → ℝ) (r : ℝ) :=
  Link.integral (fun z => polarDensity a g (coords r z))

theorem split_integral {a S : ℝ} {g : C2 → ℝ}
    (hi : IntegrableOn (polarDensity a g) (polarCell a S)) :
    IntegrableOn (polarSlice a g) (radiiCell a S) ∧
    (∫ x in polarCell a S, polarDensity a g x) =
      ∫ r in radiiCell a S, polarSlice a g r := by
  have h := split_restrict a S
  have ip := h.integrable_comp_of_integrable hi
  have e := (integral_prod _ ip).symm.trans
    (h.integral_comp splitEuler.symm.measurableEmbedding (polarDensity a g))
  have k := ip.integral_prod_left
  simp only [Function.comp_apply, split_coords] at k e
  exact ⟨k,e.symm⟩


end Ricci5.Kummer.EHBolt
