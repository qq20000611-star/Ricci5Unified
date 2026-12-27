import Ricci5.KummerOrbitCoreOrders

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
local instance instCoreModelTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


open Radial

def ehMomentum (a : ℝ) (x : C2) := Real.sqrt (radiusSq x ^ 2 + a^4)

def ehNormalValue (a : ℝ) (x u v : C2) :=
  let q := ehMomentum a x
  axisLinear x (a^2 / (Real.pi*q)) (-(a^2) / (Real.pi*q^3)) u v

def ehTripleValue (a : ℝ) (j : Bool) (e : ℍ) (x u v : C2) :=
  let q := ehMomentum a x
  e.imI * axisLinear x q (1/q) u v + e.imJ*(chartForm j u v).re + e.imK*(chartForm j u v).im

theorem axisMode_inner_value {m : Marking} {t : ℝ} (h : AxisRange m t)
    (b : Tip) (s : Bool) (x : C2) (hx : radiusSq x < m.scale.S) (a w : C2) :
    axisMode m b s (t,x) ![a,w] = ehNormalValue t x a w := by
  let S := m.scale.S
  let F := axisForm m b s (component 0)
  let q := capQ t S x
  let c := cutoff (radiusSq x/S)
  let d := capD t S x
  let u := 2*t^3 * c / q
  let v := (4*t^3 * collarProfile S x * q - d * u) / q^2
  let z := (2*Real.pi*t)⁻¹
  have hp := h.1
  have qp : 0 < q := capQ_pos hp m.scale.hS x
  have dq := axis_momentum_rate hp m.scale.hS x
  have dv := (axis_density_rate t S x).div dq qp.ne'
  have e (a w : C2) : axisMode m b s (t,x) ![a,w] =
      axisLinear x (z*u) (z*v) a w + 0*(chartForm s a w).re + 0*(chartForm s a w).im := by
    let L := ContinuousAlternatingMap.apply ℝ C2 ℝ ![a,w]
    have eq : (fun r => L (F (r,x))) =ᶠ[𝓝 t]
        fun r => axisLinear x (capQ r S x) (capD r S x / capQ r S x) a w := by
      filter_upwards [(axisRange_open m).mem_nhds h] with r hr
      change dOne (referenceOne (axisScale m r).scale (.cap b s) (component 0)) x ![a,w] = _
      rw [reference_linear]
      norm_num [component,imaginary,axisSlope,(axisScale_spec hr).1,(axisScale_spec hr).2,
        S]
    have diff : HasDerivAt (fun r => axisLinear x (capQ r S x) (capD r S x / capQ r S x) a w)
        (axisLinear x u v a w) t :=
      ((dq.div_const _).mul_const _).add ((dv.div_const _).mul_const _)
    have val := (L.hasFDerivAt.comp_hasDerivAt t (scaleRate_deriv
      (axisForm_reg h b s (component 0) x))).unique (diff.congr_of_eventuallyEq eq)
    change z * L (scaleRate F (t,x)) = _
    rw [show L (scaleRate F (t,x)) = _ from val]
    unfold axisLinear
    ring

  have hc : c = 1 := cutoff_inner ((div_lt_one m.scale.hS).mpr hx).le
  have hh : collarProfile S x = 0 := by
    rw [collarProfile,deriv_cutoff_inner ((div_lt_one m.scale.hS).mpr hx),zero_div]
  have hd : d = 1 := (inner_model t m.scale.hS hx).2
  have hq : q = ehMomentum t x := (inner_model t m.scale.hS hx).1
  simp only [e,zero_mul,add_zero,ehNormalValue,←hq]
  congr 1
  · unfold z u
    rw [hc]
    field_simp
  · unfold z v u
    rw [hc,hh,hd]
    field_simp
    ring

theorem comparison_eh_value {M : IndependentMarking} {b : Tip} (hs : (M.tip b).scale.S < modeShell)
    (s : Bool) (x : C2) (hx : radiusSq x < (M.tip b).scale.S) :
    let m := M.tip b
    ∃ (i : Bool) (f : C2 → C2), (fderiv ℝ f x).toLinearMap.det = 1 ∧
      radiusSq (f x) = radiusSq x ∧ ContDiffAt ℝ ∞ f x ∧
      (∀ e v w, M.markedTest e (.cap b s) x ![v,w] =
        ehTripleValue m.scale.a i (star m.rotation * e * m.rotation) (f x)
          (fderiv ℝ f x v) (fderiv ℝ f x w)) ∧
      ∀ v w, M.comparisonTest b (.cap b s) x ![v,w] =
        ehNormalValue m.scale.a (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  intro m
  let n := collarMark m
  have h : AxisRange n m.scale.a := collar_admissible hs
  obtain ⟨i,f,det,hr,eq,sm,ev⟩ := fixedMode_transport h b s x
  refine ⟨i,f,det,hr,sm,?_,?_⟩
  · intro e v w
    let E := star m.rotation * e * m.rotation
    change bundled (fixedCap n m.scale b s E) x ![v,w] = _
    rw [bundled_apply (fixedCap_exact _ _ _ _ _ _),eq,reference_linear,axisSlope,capQ,capD]
    have iq := inner_model m.scale.a m.scale.hS (hr.trans_lt hx)
    rw [iq.1,iq.2]
    rfl
  intro v w
  have smx : radiusSq (f x) < n.scale.S := (hr.trans_lt hx).trans_le (le_max_left _ _)
  simp only [comparisonTest,fixedTest,ite_true]
  change fixedMode n b s m.scale.a x ![v,w] = _
  rw [ev.self_of_nhds,←axisMode_inner_value h b i (f x) smx]
  change axisMode n b i (_,f x) (fderiv ℝ f x ∘ ![v,w]) = _
  congr 1
  funext j;fin_cases j <;> rfl

end Ricci5.Kummer.Forms.IndependentMarking
