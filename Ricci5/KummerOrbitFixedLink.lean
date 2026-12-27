import Ricci5.KummerOrbitDiskPrescribed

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
local instance instFixedLinkTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open CapScale Annular

def linkAxis (s : Bool) (δ u : ℝ) (q : ℍ) (α : ℂ) (v w z : C2) (t : ℝ) :=
  linkValue s ((δ,t,u,q,linkCoeff (component 0),α,v,w),z)

theorem fixedCone_scale (m : Marking) (P : BackgroundScale) {r δ : ℝ} (hr : 0 < r)
    (hd : 0 < δ) (small : m.scale.a/r ≤ δ)
    {x : C2} (hx : 2*δ^2 < flatNorm x) (v w : C2) :
    fixedCone m P (component 0) (r • x) (r • v) (r • w) =
      r^2 * linkMarked δ ((P.a/r)^4) (min (r^2/P.S) (δ^2)⁻¹)
        (star m.rotation) (linkCoeff (component 0)) x v w := by
  let q := star m.rotation
  have hq : Quaternion.normSq q = 1 := (Quaternion.normSq_star _).trans m.unit
  have hb : -(1/2:ℝ) ≤ q.re := by simpa [q] using m.band
  have ap := div_pos m.scale.ha hr
  have ge : twist (m.scale.a/r) q =ᶠ[𝓝 x] twist δ q :=
    (twist_outer_germ ap hq (x:=x) (by nlinarith [pow_le_pow_left₀ ap.le small 2])).trans
      (twist_outer_germ hd hq hx).symm
  have cap := link_cap hd (hx.trans_eq (twist_norm δ hq hb x).symm)
    ((P.a/r)^4) (r^2/P.S)
  unfold fixedCone pullPair
  rw [twist_rescale hr,twist_rescale_deriv m.scale.ha hr hq hb,
    twist_rescale_deriv m.scale.ha hr hq hb,cone_scale _ hr]
  unfold linkMarked linkForm linkEnergy
  rw [ge.self_of_nhds,ge.fderiv_eq (𝕜:=ℝ),cap.1,cap.2]

theorem fixedCap_scale (m : Marking) (P : BackgroundScale) (b : Tip) (s : Bool)
    {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ) (small : m.scale.a/r ≤ δ)
    {z : C2} (nz : z.2 ≠ 0) (hz : 2*δ^2 < radiusSq z) (v w : C2) :
    fixedCap m P b s (component 0) (dilate r z) (dilate r v) (dilate r w) =
      r^2 * linkAxis s δ (min (r^2/P.S) (δ^2)⁻¹) (star m.rotation)
        (linkRoot r z.2) v w z ((P.a/r)^4) := by
  have kn : (r^2:ℝ) • z.2 ≠ 0 := smul_ne_zero (pow_ne_zero 2 hr.ne') nz
  have sm : DifferentiableAt ℝ (capLift s ((r^2:ℝ) • z.2)) (dilate r z) :=
    ((capLift_analytic s (p:=dilate r z) kn).restrict_scalars ℝ).differentiableAt (by simp)
  have norm := linkLift_norm s (linkRoot_sq hr z.2) nz
  rw [fixedCap,ite_eq_right (show (dilate r z).2 ≠ 0 from kn),pullPair]
  change fixedCone m P (component 0) (capLift s ((r^2:ℝ) • z.2) (dilate r z))
    (fderiv ℝ (capLift s ((r^2:ℝ) • z.2)) (dilate r z) (dilate r v))
    (fderiv ℝ (capLift s ((r^2:ℝ) • z.2)) (dilate r z) (dilate r w)) = _
  rw [linkLift_scale s hr,linkLift_deriv s hr sm,linkLift_deriv s hr sm,
    fixedCone_scale m P hr hd small (hz.trans_eq norm.symm)]
  rfl

def modeEval (v w : C2) : Two →L[ℝ] ℝ :=
  let _ := two_finite
  LinearMap.toContinuousLinearMap {
    toFun := fun B => B ![v,w]
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem fixedMode_deriv (m : Marking) {t : ℝ} (h : AxisRange m t)
    (b : Tip) (s : Bool) (z v w : C2) :
    HasDerivAt (fun a => fixedCap m (axisScale m a).scale b s (component 0) z v w)
      ((2*Real.pi*t) * fixedMode m b s t z ![v,w]) t := by
  obtain ⟨i,f,_,_,eq,_,ev⟩ := fixedMode_transport h b s z
  let T := fderiv ℝ f z
  let L := modeEval (T v) (T w)
  let A := axisForm m b i (component 0)
  have d : HasDerivAt (fun a => L (A (a,f z))) (L (scaleRate A (t,f z))) t :=
    L.hasFDerivAt.comp_hasDerivAt t (scaleRate_deriv (axisForm_reg h b i _ _))
  have e : (fun a => fixedCap m (axisScale m a).scale b s (component 0) z v w) =
      (fun a => L (A (a,f z))) := funext fun _ => eq _ _ _ _
  have g : fixedMode m b s t z ![v,w] = L (axisMode m b i (t,f z)) := by
    rw [ev.self_of_nhds]
    change axisMode m b i (t,f z) (T ∘ ![v,w]) = axisMode m b i (t,f z) ![T v,T w]
    congr 1
    funext j;fin_cases j <;> rfl
  have tp := h.1
  rw [e,g,axisMode,map_smul,smul_eq_mul,mul_inv_cancel_left₀ (by positivity)]
  exact d


theorem linkAxis_smooth (s : Bool) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h t u : E → ℝ} {q : E → ℍ} {α : E → ℂ}
    {z v w : E → C2} {p : E}
    (hh : ContDiffAt ℝ ∞ h p) (ht : ContDiffAt ℝ ∞ t p) (hu : ContDiffAt ℝ ∞ u p)
    (hq : ContDiffAt ℝ ∞ q p) (ha : ContDiffAt ℝ ∞ α p)
    (hz : ContDiffAt ℝ ∞ z p) (hv : ContDiffAt ℝ ∞ v p) (hw : ContDiffAt ℝ ∞ w p)
    (hp : 0 < h p) (tp : 0 ≤ t p) (qu : Quaternion.normSq (q p) = 1)
    (qb : -(1/2:ℝ) ≤ (q p).re) (eq : α p ^ 2 = (z p).2) (nz : (z p).2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => linkAxis s (h x) (u x) (q x) (α x) (v x) (w x) (z x) (t x)) p :=
  linkPull_smooth s hh ht hu hq (contDiffAt_const (c:=linkCoeff (component 0))) ha hz hv hw
    hp tp qu qb eq nz

/-- Differentiate in the scale of the background, keeping the marking fixed.
Only the fourth-power variable changes along this line. -/
theorem fixedMode_scale (m : Marking) {t : ℝ} (h : AxisRange m t) (b : Tip) (s : Bool)
    {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ) (small : m.scale.a/r ≤ δ)
    {z : C2} (nz : z.2 ≠ 0) (hz : 2*δ^2 < radiusSq z) (v w : C2) :
    liftTwo 1 (r^2) (fixedMode m b s t (dilate r z)) ![v,w] =
      t^2 / r^4 * (2 / Real.pi) *
        deriv (linkAxis s δ (min (r^2/m.scale.S) (δ^2)⁻¹) (star m.rotation)
          (linkRoot r z.2) v w z) ((t/r)^4) := by
  let F := linkAxis s δ (min (r^2/m.scale.S) (δ^2)⁻¹) (star m.rotation) (linkRoot r z.2) v w z
  have sm : ContDiffAt ℝ ∞ F ((t/r)^4) :=
    linkAxis_smooth s contDiffAt_const contDiffAt_id contDiffAt_const contDiffAt_const
      contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const hd (by
        positivity) ((Quaternion.normSq_star _).trans m.unit)
        (by simpa using m.band) (linkRoot_sq hr z.2) nz
  have df := (sm.differentiableAt (by simp)).hasDerivAt
  have g := (((hasDerivAt_id' t).div_const r).pow 4)
  have a := (df.comp t g).const_mul (r^2)
  have e : (fun l => fixedCap m (axisScale m l).scale b s (component 0) (dilate r z)
      (dilate r v) (dilate r w)) =ᶠ[𝓝 t] (fun l => r^2 * F ((l/r)^4)) := by
    filter_upwards [(axisRange_open m).mem_nhds h] with l hl
    rw [fixedCap_scale m _ b s hr hd small nz hz,(axisScale_spec hl).1,(axisScale_spec hl).2]
  have d := (fixedMode_deriv m h b s (dilate r z) (dilate r v) (dilate r w)).unique
    (a.congr_of_eventuallyEq e)
  rw [liftTwo_eval,stretch_dilate,stretch_dilate]
  have tp := h.1
  have pp := Real.pi_pos
  change _ = t^2 / r^4 * (2 / Real.pi) * deriv F ((t/r)^4)
  simp only [Nat.cast_ofNat,Nat.reduceSub,one_mul] at d ⊢
  rw [←mul_left_cancel_iff_of_pos (show 0 < 2*Real.pi*t by positivity)]
  rw [mul_left_comm _ (r^2)⁻¹,d]
  field_simp
  ring

end Ricci5.Kummer.Forms.IndependentMarking
