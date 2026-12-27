import Ricci5.KummerOrbitNaturalTensorGram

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
local instance instAxisClosedTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open ContinuousAlternatingMap

def scaleRate (F : ℝ × C2 → Two) (z : ℝ × C2) := fderiv ℝ F z (1,0)

theorem scaleRate_deriv {F : ℝ × C2 → Two} {t : ℝ} {x : C2}
    (h : ContDiffAt ℝ ∞ F (t,x)) :
    HasDerivAt (fun r => F (r,x)) (scaleRate F (t,x)) t := by
  have s : HasFDerivAt (fun r => (r,x)) (ContinuousLinearMap.inl ℝ ℝ C2) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp t s).hasDerivAt

theorem scaleRate_closed {F : ℝ × C2 → Two} {t : ℝ} {x : C2}
    (h : ContDiffAt ℝ ∞ F (t,x))
    (cl : ∀ᶠ r in 𝓝 t, extDeriv (fun y => F (r,y)) x = 0) :
    extDeriv (fun y => scaleRate F (t,y)) x = 0 := by
  let J := ContinuousLinearMap.inr ℝ ℝ C2
  let L : ((ℝ × C2) →L[ℝ] Two) →L[ℝ] (C2 →L[ℝ] Two) :=
    (ContinuousLinearMap.compL ℝ C2 (ℝ × C2) Two).flip J
  let A : (C2 →L[ℝ] Two) →L[ℝ] (C2 [⋀^Fin 3]→L[ℝ] ℝ) := alternatizeUncurryFinCLM ℝ C2 ℝ (n:=2)
  have ev : (fun r => A (L (fderiv ℝ F (r,x)))) =ᶠ[𝓝 t] fun _ => 0 := by
    have g := ((h.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))
    filter_upwards [cl,(continuousAt_id.prodMk_nhds continuousAt_const).eventually g] with r c d
    have sy : HasFDerivAt (fun y => (r,y)) J x :=
      (hasFDerivAt_const r x).prodMk (hasFDerivAt_id x)
    have e : fderiv ℝ (fun y => F (r,y)) x = L (fderiv ℝ F (r,x)) :=
      ((d.differentiableAt (by simp)).hasFDerivAt.comp x sy).fderiv
    unfold extDeriv at c
    rw [e] at c
    exact c
  have df := ((h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have st : HasFDerivAt (fun r => (r,x)) (ContinuousLinearMap.inl ℝ ℝ C2) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  have sy : HasFDerivAt (fun y => (t,y)) J x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have eq : fderiv ℝ (fun y => scaleRate F (t,y)) x =
      L (fderiv ℝ (fderiv ℝ F) (t,x) (1,0)) := by
    have d := ((df.comp x sy).clm_apply (hasFDerivAt_const ((1,0) : ℝ × C2) x))
    unfold scaleRate
    rw [show fderiv ℝ (fun y => fderiv ℝ F (t,y) (1,0)) x = _ from d.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simpa [J,L] using (h.isSymmSndFDerivAt (by simp)).eq (0,v) (1,0)
  unfold extDeriv
  rw [eq]
  have dr := ((A.comp L).hasFDerivAt.comp t (df.comp t st)).hasDerivAt
  exact dr.unique ((hasDerivAt_const t (0 : C2 [⋀^Fin 3]→L[ℝ] ℝ)).congr_of_eventuallyEq ev)


def AxisRange (m : Marking) (t : ℝ) : Prop :=
  0 < t ∧ t^2 < m.scale.S ∧ t^4 * cutoffDerivativeBound < 2 * m.scale.S^2

theorem axisRange_open (m : Marking) : IsOpen {t | AxisRange m t} :=
  (isOpen_lt continuous_const continuous_id).inter
    ((isOpen_lt (continuous_id.pow 2) continuous_const).inter
      (isOpen_lt ((continuous_id.pow 4).mul continuous_const) continuous_const))

def axisScale (m : Marking) (t : ℝ) : Marking := by
  classical
  exact if h : AxisRange m t then
    ⟨⟨t,m.scale.S,h.1,m.scale.hS,m.scale.fit,h.2.2⟩,m.rotation,m.unit,m.band,h.2.1.le⟩
  else m

variable {m : Marking} {t : ℝ}

theorem axisScale_spec (h : AxisRange m t) :
    (axisScale m t).scale.a = t ∧ (axisScale m t).scale.S = m.scale.S := by
  simp [axisScale,h]

theorem axisScale_reg (h : AxisRange m t) : FrameSmoothAt (axisScale m) t := by
  constructor
  · apply (contDiffAt_const (c:=m.rotation)).congr_of_eventuallyEq
    filter_upwards [(axisRange_open m).mem_nhds h] with u hu
    simp [axisScale,show AxisRange m u from hu]
  · exact contDiffAt_id.congr_of_eventuallyEq (Eventually.mono ((axisRange_open m).mem_nhds h)
      fun _ hu => (axisScale_spec hu).1)
  · exact contDiffAt_const.congr_of_eventuallyEq (Eventually.mono ((axisRange_open m).mem_nhds h)
      fun _ hu => (axisScale_spec hu).2)

def axisForm (m : Marking) (b : Tip) (s : Bool) (e : ℍ) (z : ℝ × C2) : Two :=
  dOne (referenceOne (axisScale m z.1).scale (.cap b s) e) z.2

theorem axisForm_reg (h : AxisRange m t) (b : Tip) (s : Bool) (e : ℍ) (x : C2) :
    ContDiffAt ℝ ∞ (axisForm m b s e) (t,x) := by
  apply two_of_pairs
  intro v w
  simp only [axisForm,reference_value,chartFrame]
  have reg : FrameSmoothAt (axisScale m ∘ Prod.fst) (t,x) :=
    (axisScale_reg h).comp contDiffAt_fst
  exact ((contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp _
    (reg.metric_pair contDiffAt_snd v w))).add contDiffAt_const).add contDiffAt_const

def axisMode (m : Marking) (b : Tip) (s : Bool) (z : ℝ × C2) : Two :=
  (2 * Real.pi * z.1)⁻¹ • scaleRate (axisForm m b s (component 0)) z

theorem axisMode_reg (h : AxisRange m t) (b : Tip) (s : Bool) (x : C2) :
    ContDiffAt ℝ ∞ (axisMode m b s) (t,x) := by
  have tp := h.1
  have q : ContDiffAt ℝ ∞ (fun z : ℝ × C2 => (2*Real.pi*z.1)⁻¹) (t,x) := by
    apply ContDiffAt.inv <;> first | fun_prop | dsimp;positivity
  exact q.smul
    (((axisForm_reg h b s (component 0) x).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)

theorem axisMode_closed (h : AxisRange m t) (b : Tip) (s : Bool) (x : C2) :
    Mode.ClosedTwoAt (fun y => axisMode m b s (t,y)) x := by
  have a := axisForm_reg h b s (component 0) x
  have c : Mode.ClosedTwoAt (fun y => scaleRate (axisForm m b s (component 0)) (t,y)) x := by
    refine ⟨?_,scaleRate_closed a (Eventually.of_forall fun r => congrFun
      (reference_closed (axisScale m r).scale (.cap b s) (component 0)) x)⟩
    exact ((((a.fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiffAt_const (c:=((1,0) : ℝ × C2)))).comp (f:=fun y => (t,y)) x
        (contDiffAt_const.prodMk contDiffAt_id))).of_le (by simp)
  exact c.smul (2*Real.pi*t)⁻¹

end Ricci5.Kummer.Forms.IndependentMarking
