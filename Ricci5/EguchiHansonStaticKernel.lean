import Ricci5.EguchiHansonStationaryGreen
import Ricci5.EguchiHansonVolumeTraces

/-! The stationary Lichnerowicz equation gives zero divergence.
The end bound is only on the radial principal symbol. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
open scoped Quaternion RealInnerProductSpace
open Ricci5.Kummer.Radial
variable {a : ℝ} {H : Field}

def rawFlux (a : ℝ) (H : Field) := flux H (delta a H)

theorem test_flux_value (a : ℝ) (H : Field) (n : ℕ) (x : Space4) :
    testFlux a H n x=cut2 n (x 0) • rawFlux a H x := by
  simp only [testFlux,rawFlux,flux,Matrix.transpose_smul,Matrix.smul_mulVec]

theorem far_trace (a : ℝ) (H : Field) (n : ℕ) (z : EulerAngles) :
    ∀ᶠ r in atTop, testFlux a H n (coords (r,z)) 0=0 := by
  filter_upwards [eventually_ge_atTop (2*(n+1:ℝ))] with r hr
  have e : cut2 n r=0 := by
    rw [cut2,cutoff_outer ((le_div_iff₀ (by positivity)).mpr hr)]
    norm_num
  rw [test_flux_value,show coords (r,z) 0=r from rfl,e,zero_smul]
  rfl

/-- A stationary left-form component with the regularity needed by
the open box argument. The equation is pointwise, with no weak energy
identity as an input. -/
structure StaticField (a : ℝ) (H : Field) : Prop where
  smooth : ∀ y∈regularBox a, C2 H (coords y)
  left : ∀ y∈regularBox a, ∀ᶠ z in 𝓝 (coords y), LeftForm (H z)
  kernel : ∀ y∈regularBox a, tensorLichnerowicz a H (coords y)=0
  traces : ∀ n, EulerTraces a (testFlux a H n)
  gradient : ∀ n k, IntegrableOn (boxGrad a (testFlux a H n) k) (regularBox a)
  field : AEStronglyMeasurable (divergenceForm a H) (metricEndVolume a a)
  symbol : AEStronglyMeasurable (radialTerm a H) (metricEndVolume a a)
  energy : ∀ n, Integrable (testEnergy (divergenceForm a H) n) (metricEndVolume a a)

theorem StaticField.test (h : StaticField a H) (ha : 0<a) :
    StationaryTest a (divergenceForm a H) (radialTerm a H) :=
  ⟨h.field,h.symbol,h.energy,fun n => stationary_pair ha h.smooth h.left h.kernel n
    (angle_traces ha (h.traces n)) (h.gradient n)⟩

theorem asQ_zero {v : Space4} (h : asQ v=0) : v=0 := by
  funext i
  fin_cases i
  · exact congrArg (fun q : ℍ => q.re) h
  · exact congrArg (fun q : ℍ => q.imI) h
  · exact congrArg (fun q : ℍ => q.imJ) h
  · exact congrArg (fun q : ℍ => q.imK) h

theorem coords_cont : Continuous coords := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [coords] <;> fun_prop

theorem StaticField.zero (h : StaticField a H) (ha : 0<a) {C : ℝ} (hc : 0≤C)
    (b : ∀ y : EulerShell, 1≤y.1 → ‖radialTerm a H y‖≤C/y.1^2) :
    ∀ y∈regularBox a, delta a H (coords y)=0 := by
  have s := (h.test ha).vanish ha hc b
  have e : (fun y => delta a H (coords y))=ᵐ[volume.restrict (regularBox a)] fun _ => 0 :=
    ae_regularBox ha le_rfl (s.mono fun _ hy => asQ_zero hy)
  have d : ContinuousOn (fun y => delta a H (coords y)) (regularBox a) := by
    intro y m
    exact ((differentiableAt_pi.mpr (delta_diff ha (coords_chart m) (h.smooth y m))).continuousAt.comp
      coords_cont.continuousAt).continuousWithinAt
  exact fun y m => Measure.eqOn_open_of_ae_eq e (open_box a) d continuousOn_const m

end Ricci5.EguchiHanson.AngularForms.FrameJet
