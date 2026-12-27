import Ricci5.KummerOrbitAxisPair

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
local instance instAxisDefectTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open Radial

def axisDefect (P : BackgroundScale) (S : ℝ) (x : C2) :=
  let p := capQ P.a P.S x
  let q := capQ P.a S x
  2 * collarProfile S x * (p/q) + cutoff (radiusSq x/S) *
    (capD P.a P.S x - capD P.a S x * (p^2/q^2)) / (p*q)

theorem axis_momentum_rate {t S : ℝ} (ht : 0 < t) (hs : 0 < S) (x : C2) :
    HasDerivAt (fun r => capQ r S x)
      (2*t^3 * cutoff (radiusSq x/S) / capQ t S x) t := by
  have hp := capQ_pos ht hs x
  have ne : radiusSq x ^ 2 + t^4 * cutoff (radiusSq x/S) ≠ 0 := by
    rw [←momentum_sq]
    exact pow_ne_zero _ hp.ne'
  have d := ((((hasDerivAt_id' t).pow 4).mul_const
    (cutoff (radiusSq x/S))).const_add (radiusSq x^2)).sqrt ne
  convert d using 1
  · rfl
  unfold capQ momentum
  simp only [Pi.pow_apply]
  norm_num
  ring

theorem axis_density_rate (t S : ℝ) (x : C2) :
    HasDerivAt (fun r => capD r S x) (4*t^3 * collarProfile S x) t := by
  have d := ((((hasDerivAt_id' t).pow 4).mul_const (collarProfile S x)).const_add 1)
  convert d using 1
  · funext r
    unfold capD Radial.density collarProfile
    simp only [Pi.pow_apply]
    ring
  norm_num

theorem reference_mode_cross {m : Marking} {t : ℝ} (h : AxisRange m t)
    (P : BackgroundScale) (ht : P.a = t) (b : Tip) (s : Bool) (x : C2) (e : ℍ) :
    formPfCross (dOne (referenceOne P (.cap b s) e) x) (axisMode m b s (t,x)) =
      t^2 * e.imI * axisDefect P m.scale.S x / (4 * Real.pi) := by
  subst t
  let B := dOne (referenceOne P (.cap b s) e) x
  let F := axisForm m b s (component 0)
  let p := capQ P.a P.S x
  let S := m.scale.S
  have eq : (fun r => axisCross B (F (r,x))) =ᶠ[𝓝 P.a]
      fun r => e.imI * (p * (capD r S x / capQ r S x) + capQ r S x * axisSlope P x) / 4 := by
    filter_upwards [(axisRange_open m).mem_nhds h] with r hr
    simp only [axisCross_apply,F,B,axisForm,reference_axis_cross,axisSlope,
      (axisScale_spec hr).1,(axisScale_spec hr).2,p,S]
  have q := axis_momentum_rate P.ha m.scale.hS x
  have qp := capQ_pos P.ha m.scale.hS x
  have pp := capQ_pos P.ha P.hS x
  have a := (axis_density_rate P.a S x).div q qp.ne'
  have d := (((a.const_mul p).add (q.mul_const (axisSlope P x))).const_mul e.imI).div_const 4
  have v : HasDerivAt (fun r => axisCross B (F (r,x)))
      (axisCross B (scaleRate F (P.a,x))) P.a :=
    (axisCross B).hasFDerivAt.comp_hasDerivAt _ (scaleRate_deriv (axisForm_reg h b s _ _))
  have val := v.unique (d.congr_of_eventuallyEq eq)
  rw [←axisCross_apply,axisMode,map_smul,smul_eq_mul,val]
  dsimp only [axisDefect,p,S,axisSlope]
  have hp := P.ha
  field_simp
  ring


theorem comparison_cross {M : IndependentMarking} {b : Tip} (hs : (M.tip b).scale.S < modeShell)
    (s : Bool) (x : C2) (e : ℍ) :
    let m := M.tip b
    formPfCross (M.markedTest e (.cap b s) x) (M.comparisonTest b (.cap b s) x) =
      m.scale.a^2 * (star m.rotation * e * m.rotation).imI * axisDefect m.scale modeShell x /
        (4 * Real.pi) := by
  intro m
  let n := collarMark m
  let E := star m.rotation * e * m.rotation
  have h : AxisRange n m.scale.a := collar_admissible hs
  obtain ⟨i,f,det,hr,eq,_,ev⟩ := fixedMode_transport h b s x
  let T := fderiv ℝ f x
  have a (v w) : M.markedTest e (.cap b s) x ![v,w] =
      dOne (referenceOne m.scale (.cap b i) E) (f x) ![T v,T w] := by
    change bundled (fixedCap n m.scale b s E) x ![v,w] = _
    rw [bundled_apply (fixedCap_exact _ _ _ _ _ _)]
    exact eq _ _ _ _
  have d (v w) : M.comparisonTest b (.cap b s) x ![v,w] =
      axisMode n b i (m.scale.a,f x) ![T v,T w] := by
    simp only [comparisonTest,fixedTest,ite_true]
    change fixedMode n b s m.scale.a x ![v,w] = _
    rw [ev.self_of_nhds]
    change axisMode n b i (m.scale.a,f x) (T ∘ ![v,w]) = _
    congr 1
    funext j;fin_cases j <;> rfl
  rw [cross_transform (T:=T) a d,reference_mode_cross h m.scale rfl,
    show T.toLinearMap.det = 1 from det,one_mul,show n.scale.S = modeShell from max_eq_right hs.le]
  simp only [axisDefect,collarProfile,capD,capQ,hr,E]

end Ricci5.Kummer.Forms.IndependentMarking
