import Ricci5.EguchiHansonMetricShells

/-! Exact measure transformation under a change of the bolt radius.
The compactified material coordinates do not depend on that radius. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments

def dilate (a : ℝ) : EulerShell → EulerShell := Prod.map (a*·) id

theorem dilate_meas (a : ℝ) : Measurable (dilate a) :=
  (measurable_const_mul a).prodMap measurable_id

theorem radial_scale (ha : 0<a) :
    (volume.restrict (Ioi a))=ENNReal.ofReal a •
      (volume.restrict (Ioi (1:ℝ))).map (a*·) := by
  have m := Real.smul_map_volume_mul_left ha.ne'
  rw [abs_of_pos ha] at m
  have p : (a*·) ⁻¹' Ioi a=Ioi (1:ℝ) := by
    ext r
    change a<a*r ↔ 1<r
    simpa only [mul_one] using (show a*1<a*r ↔ 1<r from mul_lt_mul_iff_right₀ ha)
  have h := congrArg (fun μ : Measure ℝ => μ.restrict (Ioi a)) m
  rw [Measure.restrict_smul,Measure.restrict_map (measurable_const_mul a) measurableSet_Ioi,p] at h
  exact h.symm

theorem tail_scale (ha : 0<a) :
    tailBase a=ENNReal.ofReal a • (tailBase 1).map (dilate a) := by
  unfold tailBase dilate
  rw [radial_scale ha,Measure.prod_smul_left,
    ←Measure.map_prod_map _ _ (measurable_const_mul a) measurable_id,Measure.map_id]

theorem jacobian_scale (ha : 0<a) :
    radialJacobian ∘ dilate a=ENNReal.ofReal (a^3) • radialJacobian := by
  funext y
  change ENNReal.ofReal (Real.pi^2*(a*y.1)^3)=
    ENNReal.ofReal (a^3)*ENNReal.ofReal (Real.pi^2*y.1^3)
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem end_scale (ha : 0<a) :
    endMeasure a=ENNReal.ofReal (a^4) • (endMeasure 1).map (dilate a) := by
  have m : Measurable radialJacobian := by unfold radialJacobian; fun_prop
  have e : ((tailBase 1).map (dilate a)).withDensity radialJacobian=
      ((tailBase 1).withDensity (radialJacobian ∘ dilate a)).map (dilate a) := by
    ext1 S h
    rw [withDensity_apply _ h,setLIntegral_map h m (dilate_meas a),
      Measure.map_apply (dilate_meas a) h,withDensity_apply _ (dilate_meas a h)]
    rfl
  unfold endMeasure
  rw [tail_scale ha,withDensity_smul_measure,e,jacobian_scale ha,withDensity_smul _ m,
    Measure.map_smul,smul_smul,←ENNReal.ofReal_mul ha.le,show a*a^3=a^4 by ring]
  exact (dilate_meas a).aemeasurable

theorem open_scale (ha : 0<a) (h1 : 0<(1:ℝ)) {y : EulerShell} (m : y∈regularBox 1) :
    toOpen ha (dilate a y)=toOpen h1 y := by
  have h : dilate a y∈regularBox a := ⟨by
    change a<a*y.1
    simpa using mul_lt_mul_of_pos_left (show 1<y.1 from m.1) ha,m.2⟩
  apply Subtype.ext
  rw [toOpen_eq ha h,toOpen_eq h1 m]
  change (shrink a (a*y.1),y.2)=(shrink 1 y.1,y.2)
  have p := h1.trans m.1
  have r : a/(a*y.1)=1/y.1 := by field_simp
  rw [shrink,shrink,r]

theorem chart_scale (ha : 0<a) (h1 : 0<(1:ℝ)) :
    chartVol ha=ENNReal.ofReal (a^4) • chartVol h1 := by
  unfold chartVol
  rw [endVolume_eq ha le_rfl,end_scale ha,←endVolume_eq h1 le_rfl,Measure.map_smul,
    Measure.map_map (toOpen_meas ha) (dilate_meas a)]
  case hf => exact (toOpen_meas ha).aemeasurable
  exact congrArg (fun μ : Measure OpenChart => ENNReal.ofReal (a^4) • μ)
    (Measure.map_congr ((ae_box h1).mono (fun _ m => open_scale ha h1 m)))

end Ricci5.EguchiHanson.Link
