import Ricci5.KummerOrbitNormalError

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
local instance instAxisPfTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open Radial
variable {m : Marking} {t : ℝ}

def modePf (a S : ℝ) (x : C2) :=
  let q := capQ a S x
  let c := cutoff (radiusSq x/S)
  (a^2 / (Real.pi*q^2))^2 * (2*c*collarProfile S x*q^2 - capD a S x*c^2) / 4

theorem axisMode_pf (h : AxisRange m t) (b : Tip) (s : Bool) (x : C2) :
    formPf (axisMode m b s (t,x)) = modePf t m.scale.S x := by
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
  rw [axisLinear_pf x s (z*u) (z*v) 0 0 e]
  change _ = (t^2 / (Real.pi*q^2))^2 * (2*c*collarProfile S x*q^2 - d*c^2) / 4
  unfold z v u
  field_simp
  ring

theorem comparison_pf {M : IndependentMarking} {b : Tip}
    (hs : (M.tip b).scale.S < modeShell) (s : Bool) (x : C2) :
    formPf (M.comparisonTest b (.cap b s) x) = modePf (M.tip b).scale.a modeShell x := by
  let n := collarMark (M.tip b)
  have h : AxisRange n (M.tip b).scale.a := collar_admissible hs
  obtain ⟨i,f,det,hr,_,_,ev⟩ := fixedMode_transport h b s x
  let T := fderiv ℝ f x
  have e (v w) : M.comparisonTest b (.cap b s) x ![v,w] =
      axisMode n b i ((M.tip b).scale.a,f x) ![T v,T w] := by
    simp only [comparisonTest,fixedTest,ite_true]
    change fixedMode n b s _ x ![v,w] = _
    rw [ev.self_of_nhds]
    change axisMode n b i (_,f x) (T ∘ ![v,w]) = _
    congr 1
    funext j;fin_cases j <;> rfl
  have z := cross_transform (T:=T) e e
  rw [cross_diagonal,cross_diagonal,axisMode_pf h,show T.toLinearMap.det = 1 from det,
    one_mul,show n.scale.S = modeShell from max_eq_right hs.le] at z
  simp only [modePf,capQ,capD,collarProfile,hr] at z
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) z

end Ricci5.Kummer.Forms.IndependentMarking
