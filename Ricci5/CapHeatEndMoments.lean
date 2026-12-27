import Ricci5.CapHeatEndMeasure
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The power tail is the volume from the Eguchi--Hanson metric determinant.
On each fixed such end the period moment can be differentiated without
requiring the undifferentiated heat field to lie in L². -/
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped ENNReal RealInnerProductSpace
namespace Ricci5.EguchiHanson.PeriodForm

def metricEndVolume (a R : ℝ) : Measure EulerShell :=
  ((volume.restrict (Ioi R)).prod angularBase).withDensity
    (fun y => ENNReal.ofReal (Real.sqrt (metric a ![y.1,y.2.1,y.2.2.1,y.2.2.2]).det))

theorem endVolume_eq {a R : ℝ} (ha : 0<a) (hR : a≤R) : metricEndVolume a R=endMeasure R := by
  let μ := (volume.restrict (Ioi R)).prod angularBase
  have hr : ∀ᵐ y ∂μ, R<y.1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioi R)) (ν:=angularBase)).ae
      (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
  have hp : ∀ᵐ y ∂angularBase, y.1∈Ioc 0 Real.pi :=
    (Measure.quasiMeasurePreserving_fst (μ:=polarBase) (ν:=azimuthBase.prod azimuthBase)).ae
      (ae_restrict_mem (μ:=volume) measurableSet_Ioc)
  have hθ := (Measure.quasiMeasurePreserving_snd (μ:=volume.restrict (Ioi R)) (ν:=angularBase)).ae hp
  have meas : Measurable angularWeight := by unfold angularWeight polarWeight azimuthWeight; fun_prop
  have rad : Measurable radialJacobian := by unfold radialJacobian; fun_prop
  have angle : Measurable (fun y : EulerShell => angularWeight y.2) := meas.comp measurable_snd
  rw [endMeasure,tailBase,angularLaw_density,prod_withDensity_right meas,←withDensity_mul _ angle rad]
  apply withDensity_congr_ae
  filter_upwards [hr,hθ] with y hy ht
  have ht' : y.2.1∈Icc 0 Real.pi := ⟨ht.1.le,ht.2⟩
  have hsin := Real.sin_nonneg_of_mem_Icc ht'
  have haz : 0≤(2*Real.pi)⁻¹ := by positivity
  rw [eulerVolume_at ha y (hR.trans_lt hy) ht']
  simp only [Pi.mul_apply,angularWeight,azimuthWeight,polarWeight,radialJacobian,
    ENNReal.ofReal_mul (show 0≤(Real.sin y.2.1/2)*((2*Real.pi)⁻¹*(2*Real.pi)⁻¹) by positivity),
    ENNReal.ofReal_mul (show 0≤Real.sin y.2.1/2 by positivity),ENNReal.ofReal_mul haz]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem derivative_of_mode_moment {R σ d C A B t ε : ℝ} (hr : 0<R) (hs : 0<σ) (hd : 0<d)
    (he : 0<ε) {U V : ℝ → EulerShell → H} {Z : EulerShell → H}
    (hU : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (U s) (endMeasure R))
    (hV : AEStronglyMeasurable (V t) (endMeasure R)) (hZ : AEStronglyMeasurable Z (endMeasure R))
    (bU : ∀ᵐ y ∂endMeasure R, ‖U t y‖≤A*y.1^(-σ))
    (bZ : ∀ᵐ y ∂endMeasure R, ‖Z y‖≤B*y.1^(-(4:ℝ)))
    (bV : ∀ᵐ y ∂endMeasure R, ∀ s∈ball t ε, ‖V s y‖≤C*y.1^(-d))
    (evol : ∀ᵐ y ∂endMeasure R, ∀ s∈ball t ε, HasDerivAt (fun q => U q y) (V s y) s) :
    HasDerivAt (fun s => ∫ y, ⟪U s y,Z y⟫ ∂endMeasure R)
      (∫ y, ⟪V t y,Z y⟫ ∂endMeasure R) t := by
  have int0 := (mode_moment_tail hr hs hU.self_of_nhds hZ bU bZ).1
  have der : ∀ᵐ y ∂endMeasure R, ∀ s∈ball t ε,
      HasDerivAt (fun q => ⟪U q y,Z y⟫) ⟪V s y,Z y⟫ s := by
    filter_upwards [evol] with y hy s hs'
    simpa using (hy s hs').inner ℝ (hasDerivAt_const s (Z y))
  have major : ∀ᵐ y ∂endMeasure R, ∀ s∈ball t ε, ‖⟪V s y,Z y⟫‖≤(C*B)*y.1^(-(d+4)) := by
    filter_upwards [bZ,bV,end_radius (R:=R)] with y hz hv hy s ht
    calc
      _ ≤ ‖V s y‖*‖Z y‖ := abs_real_inner_le_norm _ _
      _ ≤ (C*y.1^(-d))*(B*y.1^(-(4:ℝ))) := mul_le_mul (hv s ht) hz (norm_nonneg _) ((norm_nonneg _).trans (hv s ht))
      _ = _ := by rw [show -(d+4)= -d + (-(4:ℝ)) by ring,Real.rpow_add (hr.trans hy)]; ring
  have hi := (radial_power_integrable hr (d:=d+4) (by linarith)).const_mul (C*B)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t he)
    (hU.mono (fun _ h => h.inner hZ)) int0 (hV.inner hZ) major hi der).2

theorem differentiated_moment_zero {U V : ℝ → EulerShell → H} {Z : EulerShell → H} {R t : ℝ}
    (d : HasDerivAt (fun s => ∫ y, ⟪U s y,Z y⟫ ∂endMeasure R) (∫ y, ⟪V t y,Z y⟫ ∂endMeasure R) t)
    (zero : ∀ᶠ s in 𝓝 t, (∫ y, ⟪U s y,Z y⟫ ∂endMeasure R)=0) :
    (∫ y, ⟪V t y,Z y⟫ ∂endMeasure R)=0 := by
  have eqn : (fun s => ∫ y, ⟪U s y,Z y⟫ ∂endMeasure R)=ᶠ[𝓝 t] (fun _ => (0:ℝ)) := zero
  exact d.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq eqn)

end Ricci5.EguchiHanson.PeriodForm
