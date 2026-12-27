import Ricci5.KummerOrbitAxisPeriod

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 420000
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
local instance instAxisNormalTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def axisCross : Two →L[ℝ] Two →L[ℝ] ℝ :=
  let _ := two_finite
  LinearMap.toContinuousLinearMap {
    toFun := crossFunctional
    map_add' := by
      intro X Y
      apply ContinuousLinearMap.ext
      intro Z
      simp only [_root_.add_apply,crossFunctional_apply]
      rw [cross_commute Z,←crossFunctional_apply,map_add,crossFunctional_apply,
        crossFunctional_apply,cross_commute X,cross_commute Y]
    map_smul' := by
      intro c X
      apply ContinuousLinearMap.ext
      intro Z
      change crossFunctional (c • X) Z = c • crossFunctional X Z
      rw [crossFunctional_apply,cross_commute,←crossFunctional_apply,map_smul,
        crossFunctional_apply,crossFunctional_apply,cross_commute] }

theorem axisCross_apply (X Y : Two) : axisCross X Y = formPfCross X Y :=
  (crossFunctional_apply X Y).trans (cross_commute Y X)

variable {m : Marking} {t : ℝ}

theorem axisForm_deriv (h : AxisRange m t) (b : Tip) (s : Bool) (x : C2) (e : ℍ) :
    HasDerivAt (fun r => axisForm m b s e (r,x))
      (e.imI • scaleRate (axisForm m b s (component 0)) (t,x)) t := by
  let F := fun r => axisForm m b s (component 0) (r,x)
  let c := axisForm m b s e (t,x) - e.imI • F t
  have eq : (fun r => axisForm m b s e (r,x)) = fun r => e.imI • F r + c := by
    funext r
    apply ContinuousAlternatingMap.ext
    intro v
    rw [show v = ![v 0,v 1] by funext i;fin_cases i <;> rfl]
    simp [F,c,axisForm,reference_value,ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,component,imaginary]
    ring
  rw [eq]
  exact ((scaleRate_deriv (axisForm_reg h b s (component 0) x)).const_smul e.imI).add_const c

theorem axisForm_cross (h : AxisRange m t) (b : Tip) (s : Bool) (x : C2) (e : ℍ) :
    axisCross (axisForm m b s e (t,x)) (axisForm m b s (component 0) (t,x)) =
      e.imI * capD t m.scale.S x / 2 := by
  have add : axisForm m b s e (t,x) + axisForm m b s (component 0) (t,x) =
      axisForm m b s (e + component 0) (t,x) := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [show v = ![v 0,v 1] by funext i;fin_cases i <;> rfl]
    simp only [ContinuousAlternatingMap.add_apply,axisForm,reference_value,
      Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add]
    ring
  rw [axisCross_apply,formPfCross,add]
  simp only [formPf,axisForm,cap_pf,(axisScale_spec h).1,(axisScale_spec h).2]
  simp [component,imaginary]
  ring

def collarProfile (S : ℝ) (x : C2) :=
  deriv Radial.cutoff (radiusSq x/S) / (2*S*radiusSq x)

theorem bil_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) {f g : ℝ → E} {p q : E}
    (a : HasDerivAt f p t) (b : HasDerivAt g q t) :
    HasDerivAt (fun r => B (f r) (g r)) (B p (g t) + B (f t) q) t := by
  have d : HasDerivAt (fun r => B (f r)) (B p) t := B.hasFDerivAt.comp_hasDerivAt t a
  exact d.clm_apply b

theorem axisForm_cross_rate (h : AxisRange m t) (b : Tip) (s : Bool) (x : C2) (e : ℍ) :
    let V := scaleRate (axisForm m b s (component 0)) (t,x)
    e.imI * axisCross V (axisForm m b s (component 0) (t,x)) +
      axisCross (axisForm m b s e (t,x)) V = 2 * e.imI * t^3 * collarProfile m.scale.S x := by
  intro V
  have d := bil_derivative axisCross (axisForm_deriv h b s x e)
    (scaleRate_deriv (axisForm_reg h b s (component 0) x))
  have eq : (fun r => axisCross (axisForm m b s e (r,x)) (axisForm m b s (component 0) (r,x))) =ᶠ[𝓝 t]
      fun r => e.imI * (1 + r^4 * collarProfile m.scale.S x) / 2 := by
    filter_upwards [(axisRange_open m).mem_nhds h] with r hr
    rw [axisForm_cross hr,capD,Radial.density,collarProfile]
    ring
  have k := (((((hasDerivAt_id' t).pow 4).mul_const (collarProfile m.scale.S x)).const_add 1).const_mul
    e.imI).div_const 2
  have val := d.unique (k.congr_of_eventuallyEq eq)
  change axisCross (e.imI • V) _ + axisCross _ V = _ at val
  rw [map_smul,_root_.smul_apply,smul_eq_mul] at val
  exact val.trans (by norm_num;ring)


theorem axisMode_cross (h : AxisRange m t) (b : Tip) (s : Bool) (x : C2) (e : ℍ) :
    formPfCross (axisForm m b s e (t,x)) (axisMode m b s (t,x)) =
      t^2 * e.imI * collarProfile m.scale.S x / (2 * Real.pi) := by
  let V := scaleRate (axisForm m b s (component 0)) (t,x)
  have d := axisForm_cross_rate h b s x (component 0)
  have g := axisForm_cross_rate h b s x e
  dsimp only at d g
  rw [show (component 0).imI = 1 by rfl,axisCross_apply,axisCross_apply,cross_commute] at d
  rw [axisCross_apply,axisCross_apply] at g
  have z : axisCross (axisForm m b s e (t,x)) V =
      e.imI * t^3 * collarProfile m.scale.S x := by
    rw [axisCross_apply]
    unfold V
    rw [cross_commute (scaleRate _ _) _] at g
    linear_combination g - (e.imI/2)*d
  rw [←axisCross_apply,axisMode,map_smul,smul_eq_mul,z]
  have tp := h.1
  field_simp

theorem axisMode_normal (h : AxisRange m t) (b : Tip) (s : Bool) {x : C2}
    (hx : radiusSq x < m.scale.S) (e : ℍ) :
    formPfCross (axisForm m b s e (t,x)) (axisMode m b s (t,x)) = 0 := by
  rw [axisMode_cross h,collarProfile,Radial.deriv_cutoff_inner ((div_lt_one m.scale.hS).mpr hx)]
  simp

end Ricci5.Kummer.Forms.IndependentMarking
