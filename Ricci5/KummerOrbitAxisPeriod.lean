import Ricci5.KummerOrbitAxisClosed

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instAxisPeriodTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {m : Marking} {t : ℝ}

theorem axisForm_bolt (h : AxisRange m t) (b : Tip) (s : Bool) (z : ℂ) :
    axisForm m b s (component 0) (t,(z,0)) ![boltInc 1,boltInc Complex.I] =
      t^2/(CapMetric.weight z)^2 := by
  have h₀ := (bolt_values t (axisScale m t).scale.hS z).1
  rw [axisForm,reference_value]
  simp [component,imaginary,chartFrame,metricFrame,HermitianCoframe.pair,verticalLinear,
    coefficient,boltInc,h₀,(axisScale_spec h).1,Complex.mul_im,-Complex.ofReal_div,-Complex.ofReal_pow]

theorem axisMode_bolt (h : AxisRange m t) (b : Tip) (s : Bool) (z : ℂ) :
    axisMode m b s (t,(z,0)) ![boltInc 1,boltInc Complex.I] =
      Real.pi⁻¹ * (1^2/(CapMetric.weight z)^2) := by
  let F := axisForm m b s (component 0)
  let L := ContinuousAlternatingMap.apply ℝ C2 ℝ ![boltInc 1,boltInc Complex.I]
  have d : HasDerivAt (fun r => L (F (r,(z,0)))) (L (scaleRate F (t,(z,0)))) t :=
    L.hasFDerivAt.comp_hasDerivAt t (scaleRate_deriv (axisForm_reg h b s _ _))
  have e : (fun r => r^2/(CapMetric.weight z)^2) =ᶠ[𝓝 t] fun r => L (F (r,(z,0))) :=
    Eventually.mono ((axisRange_open m).mem_nhds h) fun _ hr => (axisForm_bolt hr b s z).symm
  have a := (d.congr_of_eventuallyEq e).unique (((hasDerivAt_id' t).pow 2).div_const ((CapMetric.weight z)^2))
  change (2*Real.pi*t)⁻¹ * L (scaleRate F (t,(z,0))) = _
  rw [a]
  have tp := h.1
  have wp := weight_pos z
  field_simp
  ring

theorem axisMode_period (h : AxisRange m t) (b : Tip) (s : Bool) :
    let f := fun z : ℂ => axisMode m b s (t,(z,0)) ![boltInc 1,boltInc Complex.I]
    Integrable f ∧ (∫ z, f z) = 1 := by
  intro f
  have e : (∫ z, f z) = 1 := by
    simp only [f,axisMode_bolt h,integral_const_mul,exceptional_chart_area]
    simp [Real.pi_ne_zero]
  exact ⟨Integrable.of_integral_ne_zero (by rw [e];norm_num),e⟩

theorem axisMode_outer (h : AxisRange m t) (b : Tip) (s : Bool) {x : C2}
    (hx : 2*m.scale.S < radiusSq x) : axisMode m b s (t,x) = 0 := by
  let F := axisForm m b s (component 0)
  have e : (fun r => F (r,x)) =ᶠ[𝓝 t] fun _ => F (t,x) := by
    filter_upwards [(axisRange_open m).mem_nhds h] with r hr
    apply ContinuousAlternatingMap.ext
    intro v
    rw [show v = ![v 0,v 1] by funext i;fin_cases i <;> rfl]
    have ht := Radial.outer_model t m.scale.hS hx
    have hu := Radial.outer_model r m.scale.hS hx
    simp only [F,axisForm,reference_value,chartFrame,metricFrame,capQ,capD,
      (axisScale_spec hr).1,(axisScale_spec hr).2,(axisScale_spec h).1,(axisScale_spec h).2,
      ht.1,ht.2,hu.1,hu.2]
  have z : scaleRate F (t,x) = 0 :=
    (scaleRate_deriv (axisForm_reg h b s _ _)).unique
      ((hasDerivAt_const t (F (t,x))).congr_of_eventuallyEq e)
  exact (congrArg ((2*Real.pi*t)⁻¹ • ·) z).trans (smul_zero _)

end Ricci5.Kummer.Forms.IndependentMarking
