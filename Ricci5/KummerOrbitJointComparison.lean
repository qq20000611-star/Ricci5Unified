import Ricci5.KummerOrbitForcedGrid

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
local instance instJointComparisonTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open Radial

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {z : U}
    {m n : U → Marking} {x v w : U → C2}

theorem FrameSmoothAt.fixed_cone (h : FrameSmoothAt m z) (g : FrameSmoothAt n z)
    (e : ℍ) (hx : ContDiffAt ℝ ∞ x z) (hp : 0 < flatNorm (x z))
    (hv : ContDiffAt ℝ ∞ v z) (hw : ContDiffAt ℝ ∞ w z) :
    ContDiffAt ℝ ∞ (fun t => fixedCone (m t) (n t).scale e (x t) (v t) (w t)) z := by
  have ht := h.twisted hx
  have pos : 0 < flatNorm (Forms.twist (m z).scale.a (star (m z).rotation) (x z)) := by
    rwa [twist_norm _ ((Quaternion.normSq_star _).trans (m z).unit) (by simpa using (m z).band)]
  have dl := h.twisted_deriv hx
  have a := dl.clm_apply hv
  have b := dl.clm_apply hw
  have c := b.const_smul Complex.I
  have f := area_joint a b
  exact ((contDiffAt_const.mul (((g.cone_energy ht pos (a.sub c)).sub
    (g.cone_energy ht pos (a.add c))).div_const 4)).add
      (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp z f))).add
        (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp z f))

theorem FrameSmoothAt.fixed_cap (h : FrameSmoothAt m z) (g : FrameSmoothAt n z)
    (hx : ContDiffAt ℝ ∞ x z) (b : Tip) (s : Bool) (e : ℍ) :
    ContDiffAt ℝ ∞ (fun t => bundled (fixedCap (m t) (n t).scale b s e) (x t)) z := by
  apply two_of_pairs
  intro v w
  have eq (t) := bundled_apply (fixedCap_exact (m t) (n t).scale b s e (x t)) v w
  simp_rw [eq]
  by_cases hz : (x z).2 = 0
  · have sm : ContDiffAt ℝ ∞ (fun t => dOne (referenceOne (n t).scale (.cap b s) e)
        (x t) ![v,w]) z := by
      simp only [reference_value,chartFrame]
      exact ((contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp z
        (g.metric_pair hx v w))).add contDiffAt_const).add contDiffAt_const
    apply sm.congr_of_eventuallyEq
    have near : ∀ᶠ t in 𝓝 z, radiusSq (x t) < (m t).scale.a^2 :=
      (radiusSq_continuous.continuousAt.comp hx.continuousAt).eventually_lt
        (h.core.pow 2).continuousAt
        (by simpa [Function.comp,radiusSq,hz] using sq_pos_of_pos (m z).scale.ha)
    exact near.mono fun t ht => fixedCap_inner _ _ _ _ _ ht v w
  have hf : ContDiffAt ℝ ∞ (capLift s (x z).2) (x z) :=
    ((capLift_analytic s hz).restrict_scalars ℝ).of_le le_top
  have dl := (hf.fderiv_right (m:=∞) (by simp)).comp z hx
  have pos : 0 < flatNorm (capLift s (x z).2 (x z)) :=
    (lift_norm s hz hz).symm ▸ radiusSq_pos hz
  have sm := h.fixed_cone g e (hf.comp z hx) pos
    (dl.clm_apply (contDiffAt_const (c:=v))) (dl.clm_apply (contDiffAt_const (c:=w)))
  apply sm.congr_of_eventuallyEq
  have hc := (localRoot_analytic hz).comp (x z) (contDiffAt_snd (𝕜:=ℂ) (n:=⊤))
  filter_upwards [hx.snd.continuousAt.eventually_ne hz,
    hx.continuousAt.tendsto.eventually (hc.eventually (by decide))] with t ht ht'
  rw [fixedCap_branch _ _ b s e ht hz ht'.continuousAt]
  rfl

theorem FrameSmoothAt.collar (h : FrameSmoothAt m z) (hs : (m z).scale.S < modeShell) :
    FrameSmoothAt (fun t => collarMark (m t)) z := by
  refine ⟨h.rot,h.core,?_⟩
  apply (contDiffAt_const (c:=modeShell)).congr_of_eventuallyEq
  filter_upwards [h.shell.continuousAt.eventually_lt continuousAt_const hs] with t ht
  exact max_eq_right ht.le

theorem FrameSmoothAt.axis {r : U → ℝ} (h : FrameSmoothAt m z)
    (hr : ContDiffAt ℝ ∞ r z) (hz : AxisRange (m z) (r z)) :
    FrameSmoothAt (fun t => axisScale (m t) (r t)) z := by
  have ev : ∀ᶠ t in 𝓝 z, AxisRange (m t) (r t) :=
    (hr.continuousAt.eventually (lt_mem_nhds hz.1)).and
      (((hr.pow 2).continuousAt.eventually_lt h.shell.continuousAt hz.2.1).and
        (((hr.pow 4).mul contDiffAt_const).continuousAt.eventually_lt
          (contDiffAt_const.mul (h.shell.pow 2)).continuousAt hz.2.2))
  refine ⟨h.rot.congr_of_eventuallyEq ?_,hr.congr_of_eventuallyEq
    (ev.mono fun _ ht => (axisScale_spec ht).1),
    h.shell.congr_of_eventuallyEq (ev.mono fun _ ht => (axisScale_spec ht).2)⟩
  filter_upwards [ev] with t ht
  simp [axisScale,ht]


/-- Vary the EH scale in the last argument, keeping the twist fixed while
taking the partial derivative. The resulting form is jointly smooth. -/
theorem FrameSmoothAt.fixed_mode (h : FrameSmoothAt m z) (hx : ContDiffAt ℝ ∞ x z)
    {r : U → ℝ} (hr : ContDiffAt ℝ ∞ r z) (hz : AxisRange (m z) (r z)) (b : Tip) (s : Bool) :
    ContDiffAt ℝ ∞ (fun t => fixedMode (m t) b s (r t) (x t)) z := by
  let F : U → ℝ → Two := fun t a =>
    bundled (fixedCap (m t) (axisScale (m t) a).scale b s (component 0)) (x t)
  have hm : FrameSmoothAt (m ∘ Prod.fst : U × ℝ → Marking) (z,r z) :=
    FrameSmoothAt.comp (f:=Prod.fst) h contDiffAt_fst
  have joint : ContDiffAt ℝ ∞ (uncurry F) (z,r z) :=
    hm.fixed_cap (hm.axis contDiffAt_snd hz) (hx.comp _ contDiffAt_fst) b s (component 0)
  have d : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (F t) (r t)) z := joint.fderiv hr (by simp)
  have p : ContDiffAt ℝ ∞ (fun t => (2 * Real.pi * r t)⁻¹) z :=
    ((contDiffAt_const (c:=2*Real.pi)).mul hr).inv (mul_ne_zero (by positivity) hz.1.ne')
  exact p.smul (d.clm_apply (contDiffAt_const (c:=(1:ℝ))))

variable {c C ε : ℝ} {a : ModeConstants c C}

theorem GluingChart.comparison_regular (i : GluingChart a ε) {b : Tip} {j : Bool}
    (cap : i.z.i = .cap b j) {u} (hu : u ∈ a.ball) {x} (hx : x ∈ modeBall) :
    ContDiffAt ℝ ∞ (uncurry (i.z.site.alphaRead i.s b)) (u,x) := by
  let k := i.z.site
  let m := fun t : Labels × C2 => (i.s t.1).M.tip b
  have h : FrameSmoothAt m (u,x) :=
    FrameSmoothAt.comp (m:=fun t => (i.s t).M.tip b) (f:=Prod.fst) (i.mark_smooth hu b) contDiffAt_fst
  have ch := h.collar ((i.s u).shell b)
  have d := ch.fixed_mode ((zoom_smooth k.o k.r k.t).contDiffAt.comp (u,x) contDiffAt_snd)
    h.core (collar_admissible ((i.s u).shell b)) b j
  apply ((liftTwo k.r k.t).contDiff.contDiffAt.comp _ d).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt (isOpen_ball.mem_nhds hx)] with t ht
  exact (k.cap_comparison ((i.s t.1).shell b) (c:=b) (j:=j) cap ht).trans (ite_eq_left rfl)

end Ricci5.Kummer.Forms.IndependentMarking
