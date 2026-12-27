import Ricci5.EguchiHansonClosedEnd
import Ricci5.CapHeatEndMoments

/-! Componentwise L² estimate in Euler coordinates. The end volume
comes from the determinant of the physical Eguchi–Hanson metric.
The ALE coordinate radius is the metric's Euler coordinate r here. -/
noncomputable section
open Filter Set MeasureTheory
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf Ricci5.EguchiHanson.PeriodForm

def polarLift (y : EulerShell) : Source :=
  let θ := y.2.1/2
  let α := (y.2.2.2+y.2.2.1)/2
  let β := (y.2.2.2-y.2.2.1)/2
  y.1 • ![Real.cos θ*Real.cos α,Real.cos θ*Real.sin α,
    Real.sin θ*Real.cos β,Real.sin θ*Real.sin β]

theorem polarLift_continuous : Continuous polarLift := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [polarLift] <;> fun_prop

theorem polarLift_mass (y : EulerShell) : mass (polarLift y)=y.1^2 := by
  have unit (t a b : ℝ) :
      mass ![Real.cos t*Real.cos a,Real.cos t*Real.sin a,
        Real.sin t*Real.cos b,Real.sin t*Real.sin b]=1 := by
    simp [mass]
    rw [show (Real.cos t*Real.cos a)^2+(Real.cos t*Real.sin a)^2+
      (Real.sin t*Real.cos b)^2+(Real.sin t*Real.sin b)^2=
      Real.cos t^2*(Real.sin a^2+Real.cos a^2)+Real.sin t^2*(Real.sin b^2+Real.cos b^2) by ring]
    simp [Real.sin_sq_add_cos_sq,Real.cos_sq_add_sin_sq]
  dsimp only [polarLift]
  rw [mass_scale,unit,mul_one]

theorem closed_end_L2 {F : Components} {C a R : ℝ} (data : ∀ i j, EndData (F i j) C)
    (dF : ClosedEnd F) (ha : 0<a) (haR : a≤R) (hR : 1≤R) (i j : Fin 4) :
    MemLp (F i j ∘ polarLift) 2 (metricEndVolume a R) ∧
      (∫ y, ‖F i j (polarLift y)‖^2 ∂metricEndVolume a R)≤
        (16*C/3)^2*(Real.pi^2*R^(-(2:ℝ))/2) := by
  rw [endVolume_eq ha haR]
  let s := {y : EulerShell | R<y.1}
  have hs : MeasurableSet s := measurableSet_lt measurable_const measurable_fst
  have hc : ContinuousOn (F i j ∘ polarLift) s := by
    intro y hy
    have hr : 1<y.1 := hR.trans_lt hy
    have hm : 1≤mass (polarLift y) := by rw [polarLift_mass]; nlinarith
    exact (((data i j).smooth _ hm).continuousAt.comp polarLift_continuous.continuousAt).continuousWithinAt
  have hm := hc.aestronglyMeasurable (μ:=endMeasure R) hs
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ y ∂endMeasure R, y∈s from end_radius)] at hm
  have bound : ∀ᵐ y ∂endMeasure R, ‖(F i j ∘ polarLift) y‖≤(16*C/3)*y.1^(-((1:ℝ)+2)) := by
    filter_upwards [end_radius (R:=R)] with y hy
    have hr : 1<y.1 := hR.trans_lt hy
    rw [Function.comp_apply,Real.norm_eq_abs,Real.rpow_neg (by linarith : 0≤y.1),
      show (1:ℝ)+2=↑(3:ℕ) by norm_num,Real.rpow_natCast,←div_eq_mul_inv]
    exact closed_end_decay data dF i j hr (polarLift_mass y)
  simpa only [mul_one,Function.comp_apply] using
    heat_derivative_L2 (ha.trans_le haR) (by norm_num : (0:ℝ)<1) hm bound

end Ricci5.Kummer.FlatCone.Exterior
