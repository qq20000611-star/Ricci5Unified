import Ricci5.EguchiHansonDivergenceDensity

/-! Pass from the frame divergence to its integral with the actual
metric measure. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm

variable {a : ℝ} {V : VField}

theorem flux_derivatives (ha : 0<a)
    (v : ∀ y∈regularBox a, VD V (coords y)) :
    BoxDeriv a (boxFlux a V) (boxGrad a V) := by
  have d (p) (y) (m : y∈regularBox a) :=
    line_deriv (densitized_diff ha (coords_chart m) (v y m) p) p
  constructor
  · intro y m
    have e : vary (coords y) 0=fun t => coords (t,y.2) := by
      funext t k; fin_cases k <;> rfl
    have h := d 0 y m
    rw [e] at h
    exact h
  · intro y m
    have e : vary (coords y) 1=fun t => coords (y.1,t,y.2.2) := by
      funext t k; fin_cases k <;> rfl
    have h := d 1 y m
    rw [e] at h
    exact h
  · intro y m
    have e : vary (coords y) 2=fun t => coords (y.1,y.2.1,t,y.2.2.2) := by
      funext t k; fin_cases k <;> rfl
    have h := d 2 y m
    rw [e] at h
    exact h
  · intro y m
    have e : vary (coords y) 3=fun t => coords (y.1,y.2.1,y.2.2.1,t) := by
      funext t k; fin_cases k <;> rfl
    have h := d 3 y m
    rw [e] at h
    exact h

theorem integral_divergence (ha : 0<a) (v : ∀ y∈regularBox a, VD V (coords y))
    (t : BoxTrace a (boxFlux a V)) (i : ∀ k, IntegrableOn (boxGrad a V k) (regularBox a)) :
    (∫ y, divergence a V (coords y) ∂metricEndVolume a a)=0 := by
  rw [box_integral ha]
  refine Eq.trans ?_ (open_stokes t (flux_derivatives ha v) i)
  exact setIntegral_congr_fun (open_box a).measurableSet
    fun y m => divergence_density ha (coords_chart m) (v y m)

end Ricci5.EguchiHanson.AngularForms.FrameJet
