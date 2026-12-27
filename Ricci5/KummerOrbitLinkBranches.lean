import Ricci5.KummerOrbitBoltRate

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

open CapScale Annular
open private cap_branch from Ricci5.KummerMarkedCapForms
theorem link_value_uniform (b : Tip) (s : Bool) {r δ : ℝ}
    (hr : 0 < r) (hd : 0 < δ) {z : C2} (nz : z.2 ≠ 0) (hz : 2*δ^2 < radiusSq z)
    (j : Fin 3) (v w : C2) :
    ∀ᶠ y in 𝓝 z, ∀ M : IndependentMarking, M.unitFrame (.cap b s) r y j ![v,w] = linkValue s (linkData (M.tip b) r δ z.2 j v w,y) := by
  let k := (r^2:ℝ) • z.2
  have kn : k ≠ 0 := smul_ne_zero (pow_ne_zero 2 hr.ne') nz
  have sm : ∀ᶠ p in 𝓝 (dilate r z), DifferentiableAt ℝ (capLift s k) p :=
    ((capLift_analytic s (p:=dilate r z) kn).eventually (by decide)).mono fun _ h =>
      (h.restrict_scalars ℝ).differentiableAt (by simp)
  have co : ∀ᶠ p in 𝓝 (dilate r z), ContinuousAt (fun y : C2 => localRoot k y.2) p :=
    (continuous_snd.continuousAt.eventually ((localRoot_analytic kn).eventually (by decide))).mono
      fun _ h => h.continuousAt.comp continuous_snd.continuousAt
  have ds := (dilate_continuous r).continuousAt (x:=z)
  filter_upwards [ds.eventually sm,ds.eventually co,continuous_snd.continuousAt.eventually_ne nz,
    continuousAt_const.eventually_lt radiusSq_continuous.continuousAt hz] with y hy cy ny ry
  have pn : (dilate r y).2 ≠ 0 := smul_ne_zero (pow_ne_zero 2 hr.ne') ny
  have norm : flatNorm (linkLift s (linkRoot r z.2) y) = radiusSq y := by
    have eq := lift_norm s kn pn
    rw [show k = _ from rfl,linkLift_scale s hr,flatNorm_scale,dilate_radius] at eq
    exact mul_left_cancel₀ (pow_ne_zero 2 hr.ne') eq
  intro M
  let N := M.tip b
  rw [unitFrame,liftTwo_eval,stretch_dilate,stretch_dilate,stretch_dilate]
  change _ * bundled (N.field (component j) (.cap b s)) (dilate r y) ![_,_] = _
  rw [bundled_apply (N.field_exact _ _ _)]
  change _ * capField N.scale N.rotation (component j) b s _ _ _ = _
  rw [cap_branch N.scale N.unit N.band _ b s pn kn cy,pullPair,linkLift_scale s hr,
    linkLift_deriv s hr hy,linkLift_deriv s hr hy,link_marked_scale N hr hd (ry.trans_eq norm.symm),
    one_mul,inv_mul_cancel_left₀ (pow_ne_zero 2 hr.ne')]
  rfl



def linkCut (η : ℝ) (i : Fin 3) := ((i.val:ℝ)+1)*Real.sqrt (η/36)

theorem linkCut_size {η : ℝ} (hp : 0 < η) (i : Fin 3) :
    0 < linkCut η i ∧ 2*(linkCut η i)^2 < η := by
  have e := Real.sq_sqrt (show 0 ≤ η/36 by positivity)
  unfold linkCut
  refine ⟨by positivity,?_⟩
  rw [mul_pow,e]
  fin_cases i <;> norm_num <;> linarith

theorem linkCut_avoids {η : ℝ} (hp : 0 < η) (a b : ℝ) :
    ∃ i : Fin 3, a ≠ linkCut η i ∧ b ≠ (linkCut η i ^ 2)⁻¹ := by
  have inj : Injective (linkCut η) := by
    intro i j e
    have p : 0 < Real.sqrt (η/36) := by positivity
    unfold linkCut at e
    have t := add_right_cancel (mul_right_cancel₀ p.ne' e)
    exact Fin.ext (by exact_mod_cast t)
  have q : Injective (fun i => (linkCut η i ^ 2)⁻¹) := fun i j e =>
    inj ((sq_eq_sq₀ (linkCut_size hp i).1.le (linkCut_size hp j).1.le).mp (inv_injective e))
  have l (i j) (h : i ≠ j) : linkCut η i ≠ linkCut η j := inj.ne h
  have r (i j) (h : i ≠ j) : (linkCut η i ^ 2)⁻¹ ≠ (linkCut η j ^ 2)⁻¹ := q.ne h
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  grind

def linkUpdate (a b : Bool) : ChangeData × LinkData → LinkData
  | ((q,e,l,_,g),(h,t,u,_,_,α,v,w)) =>
    (if a then h*l else h,t*l^4,if b then u*g else u,q,e,α,v,w)

theorem linkUpdate_smooth (a b : Bool) : ContDiff ℝ ∞ (linkUpdate a b) := by
  unfold linkUpdate; cases a <;> cases b <;> simp <;> fun_prop


theorem max_branch {f g : Labels → ℝ} {u : Labels} {δ : ℝ}
    (ct : ContinuousAt f u) (ne : f u ≠ δ)
    (eq : ∀ w, f u * g w = f w) :
    ∃ a : Bool, ∀ᶠ w in 𝓝 u, (if a then max (f u) δ * g w else max (f u) δ) = max (f w) δ := by
  rcases lt_or_gt_of_ne ne with h|h
  · refine ⟨false,?_⟩
    filter_upwards [ct.eventually (gt_mem_nhds h)] with w hw
    simp [max_eq_right h.le,max_eq_right hw.le]
  · refine ⟨true,?_⟩
    filter_upwards [ct.eventually (lt_mem_nhds h)] with w hw
    simp [max_eq_left h.le,max_eq_left hw.le,eq]

theorem min_branch {f g : Labels → ℝ} {u : Labels} {δ : ℝ}
    (ct : ContinuousAt f u) (ne : f u ≠ δ)
    (eq : ∀ w, f u * g w = f w) :
    ∃ a : Bool, ∀ᶠ w in 𝓝 u, (if a then min (f u) δ * g w else min (f u) δ) = min (f w) δ := by
  rcases lt_or_gt_of_ne ne with h|h
  · refine ⟨true,?_⟩
    filter_upwards [ct.eventually (gt_mem_nhds h)] with w hw
    simp [min_eq_left h.le,min_eq_left hw.le,eq]
  · refine ⟨false,?_⟩
    filter_upwards [ct.eventually (lt_mem_nhds h)] with w hw
    simp [min_eq_right h.le,min_eq_right hw.le]

theorem linkUpdate_germ {R r η : ℝ} (rp : 0 < R) (hr : 0 < r) (hp : 0 < η)
    {p u : Labels} {s : Tip → Bool} {M : Labels → IndependentMarking}
    (real : ∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s)
    (b : Tip) (j : Fin 3) (k : ℂ) (v t : C2) :
    ∃ (i : Fin 3) (a c : Bool), ∀ᶠ w in 𝓝 u,
      linkUpdate a c (frameChange s b j (p+w) (p+u),linkData ((M u).tip b) r (linkCut η i) k j v t) =
        linkData ((M w).tip b) r (linkCut η i) k j v t := by
  let f := fun w => ((M w).tip b).scale.a / r
  let g := fun w => r^2 / ((M w).tip b).scale.S
  obtain ⟨i,ne,nf⟩ := linkCut_avoids hp (f u) (g u)
  obtain ⟨x,y⟩ := frame_param_cont rp real b
  have ap := ((M u).tip b).scale.ha
  have sp := ((M u).tip b).scale.hS
  have l (w) : f u * (((M w).tip b).scale.a / ((M u).tip b).scale.a) = f w := by
    unfold f;field_simp
  have m (w) : g u * (((M u).tip b).scale.S / ((M w).tip b).scale.S) = g w := by
    have wp := ((M w).tip b).scale.hS
    unfold g;field_simp
  obtain ⟨a,ha⟩ := max_branch (f:=f) (x.div_const r) ne l
  obtain ⟨c,hc⟩ := min_branch (f:=g) (continuousAt_const.div y sp.ne') nf m
  refine ⟨i,a,c,?_⟩
  filter_upwards [ha,hc,real] with w hw hw' h
  rw [frameChange_eq rp real.self_of_nhds h]
  unfold f at hw; unfold g at hw'
  have t4 := congrArg (fun a : ℝ => a^4) (l w)
  simp only [f,mul_pow] at t4
  simp only [linkUpdate,linkData,hw,hw',t4]

end Ricci5.Kummer.Forms.IndependentMarking
