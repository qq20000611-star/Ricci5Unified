import Ricci5.KummerOrbitFixedCap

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
local instance instFixedModeTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open ContinuousAlternatingMap

theorem fixedCap_exact (m : Marking) (P : BackgroundScale) (b : Tip) (s : Bool) (e : ℍ) (x : C2) :
    LocallyExact (fixedCap m P b s e) x := by
  obtain ⟨i,f,_,_,ev⟩ := fixedCap_transport m b s x
  have a := locallyExact_dOne (referenceOne_smooth P (.cap b i) e) (f x)
  apply (a.pull (ev.mono fun _ h => h.1)).congr
  exact ev.mono fun y hy => funext fun v => funext fun w => (hy.2 P e v w).symm

def fixedMode (m : Marking) (b : Tip) (s : Bool) (t : ℝ) (x : C2) : Two :=
  (2*Real.pi*t)⁻¹ • deriv (fun r => bundled (fixedCap m (axisScale m r).scale b s (component 0)) x) t

variable {m : Marking} {t : ℝ} {b : Tip} {s i : Bool} {x : C2}

theorem fixedMode_pull (h : AxisRange m t) {y : C2} {D : C2 →L[ℝ] C2}
    (eq : ∀ P e v w, fixedCap m P b s e x v w =
      dOne (referenceOne P (.cap b i) e) y ![D v,D w]) :
    fixedMode m b s t x = (axisMode m b i (t,y)).compContinuousLinearMap D := by
  let L : Two →L[ℝ] Two := compContinuousLinearMapCLM D
  let F := axisForm m b i (component 0)
  have e : (fun r => bundled (fixedCap m (axisScale m r).scale b s (component 0)) x) =
      fun r => L (F (r,y)) := by
    funext r
    apply ContinuousAlternatingMap.ext
    intro v
    rw [show v = ![v 0,v 1] by funext j;fin_cases j <;> rfl,
      bundled_apply (fixedCap_exact _ _ _ _ _ _),eq]
    change _ = F (r,y) (D ∘ ![v 0,v 1])
    rw [show D ∘ ![v 0,v 1] = ![D (v 0),D (v 1)] by funext j;fin_cases j <;> rfl]
    rfl
  have d : HasDerivAt (fun r => L (F (r,y))) (L (scaleRate F (t,y))) t :=
    L.hasFDerivAt.comp_hasDerivAt t (scaleRate_deriv (axisForm_reg h b i _ _))
  rw [fixedMode,e,d.deriv]
  exact (map_smul L _ _).symm

theorem fixedMode_transport (h : AxisRange m t) (b : Tip) (s : Bool) (x : C2) :
    ∃ (i : Bool) (f : C2 → C2), (fderiv ℝ f x).toLinearMap.det = 1 ∧
      radiusSq (f x) = radiusSq x ∧
      (∀ P e v w, fixedCap m P b s e x v w =
        dOne (referenceOne P (.cap b i) e) (f x) ![fderiv ℝ f x v,fderiv ℝ f x w]) ∧
      ContDiffAt ℝ ∞ f x ∧ fixedMode m b s t =ᶠ[𝓝 x]
        fun y => (axisMode m b i (t,f y)).compContinuousLinearMap (fderiv ℝ f y) := by
  obtain ⟨i,f,hf,hr,ev⟩ := fixedCap_transport m b s x
  exact ⟨i,f,hf,hr,ev.self_of_nhds.2,ev.self_of_nhds.1,
    ev.mono fun y hy => fixedMode_pull h hy.2⟩

theorem fixedMode_closed (h : AxisRange m t) (b : Tip) (s : Bool) (x : C2) :
    ContDiffAt ℝ ∞ (fixedMode m b s t) x ∧ extDeriv (fixedMode m b s t) x = 0 := by
  obtain ⟨i,f,_,_,_,sm,ev⟩ := fixedMode_transport h b s x
  let U := fun y => axisMode m b i (t,y)
  have reg : ContDiffAt ℝ ∞ U (f x) := (axisMode_reg h b i _).comp (f:=fun y => (t,y))
    (f x) (contDiffAt_const.prodMk contDiffAt_id)
  constructor
  · apply ContDiffAt.congr_of_eventuallyEq _ ev
    apply two_of_pairs
    intro v w
    have df := sm.fderiv_right (m:=∞) (by simp)
    have a := df.clm_apply (contDiffAt_const (c:=v))
    have d := df.clm_apply (contDiffAt_const (c:=w))
    have g : ContDiffAt ℝ ∞ (fun y => insertDir (fderiv ℝ f y v) (U (f y)) (fderiv ℝ f y w)) x := by
      let I := insertion
      exact ((I.contDiff.contDiffAt.comp x a).clm_apply (reg.comp x sm)).clm_apply d
    apply g.congr_of_eventuallyEq
    filter_upwards with y
    rw [insertDir_apply]
    change U (f y) (fderiv ℝ f y ∘ ![v,w]) = _
    congr 1
    funext j;fin_cases j <;> rfl
  rw [ev.extDeriv_eq,extDeriv_pullback (ω:=U) (reg.differentiableAt (by simp)) sm (by simp)]
  rw [(axisMode_closed h b i (f x)).2]
  rfl


theorem fixedMode_inner (h : AxisRange m t) (b : Tip) (s : Bool) {x : C2}
    (hx : radiusSq x < m.scale.a^2) :
    fixedMode m b s t x = axisMode m b s (t,x) := by
  have e := fixedMode_pull (b:=b) (s:=s) (i:=s) (y:=x) (D:=ContinuousLinearMap.id ℝ C2)
    h (fun P e => fixedCap_inner m P b s e hx)
  exact e.trans rfl

theorem fixedMode_period (h : AxisRange m t) (b : Tip) (s : Bool) :
    Integrable (boltTrace (fixedMode m b s t)) ∧ (∫ z, boltTrace (fixedMode m b s t) z) = 1 := by
  have e : boltTrace (fixedMode m b s t) = boltTrace (fun x => axisMode m b s (t,x)) := by
    funext z
    rw [boltTrace,fixedMode_inner h b s (by simpa [radiusSq] using sq_pos_of_pos m.scale.ha)]
    rfl
  rw [e]
  exact axisMode_period h b s

theorem fixedMode_outer (h : AxisRange m t) (b : Tip) (s : Bool) {x : C2}
    (hx : 2*m.scale.S < radiusSq x) : fixedMode m b s t x = 0 := by
  obtain ⟨i,f,_,hr,_,_,ev⟩ := fixedMode_transport h b s x
  rw [ev.self_of_nhds]
  dsimp only
  rw [axisMode_outer h b i (hr.symm ▸ hx : 2*m.scale.S < radiusSq (f x))]
  rfl

theorem fixedMode_cross (h : AxisRange m t) (b : Tip) (s : Bool) (x : C2) (e : ℍ) :
    formPfCross (bundled (fixedCap m (axisScale m t).scale b s e) x) (fixedMode m b s t x) =
      t^2 * e.imI * collarProfile m.scale.S x / (2 * Real.pi) := by
  obtain ⟨i,f,det,hr,eq,_,ev⟩ := fixedMode_transport h b s x
  let T := fderiv ℝ f x
  have a (v w) : bundled (fixedCap m (axisScale m t).scale b s e) x ![v,w] =
      axisForm m b i e (t,f x) ![T v,T w] := by
    rw [bundled_apply (fixedCap_exact _ _ _ _ _ _)]
    exact eq _ _ _ _
  have d (v w) : fixedMode m b s t x ![v,w] = axisMode m b i (t,f x) ![T v,T w] := by
    rw [ev.self_of_nhds]
    change axisMode m b i (t,f x) (T ∘ ![v,w]) = _
    congr 1
    funext j;fin_cases j <;> rfl
  rw [cross_transform (T:=T) a d,axisMode_cross h,show T.toLinearMap.det = 1 from det,one_mul,
    collarProfile,collarProfile,hr]

theorem fixedCap_marked (m : Marking) (b : Tip) (s : Bool) (e : ℍ) :
    fixedCap m m.scale b s (star m.rotation * e * m.rotation) = m.field e (.cap b s) := rfl

end Ricci5.Kummer.Forms.IndependentMarking
