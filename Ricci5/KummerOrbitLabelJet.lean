import Ricci5.KummerOrbitRelativeSymbol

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
local instance instLabelJetTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def labelJet : List Labels → (Labels → E) → Labels → E
  | [], f => f
  | p::l, f => fun u => fderiv ℝ (labelJet l f) u p

theorem labelJet_smooth (l : List Labels) {f : Labels → E} {u : Labels}
    (h : ContDiffAt ℝ ∞ f u) : ContDiffAt ℝ ∞ (labelJet l f) u := by
  induction l with
  | nil => exact h
  | cons p l ih => exact (ih.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem labelJet_germ (l : List Labels) {f g : Labels → E} {u : Labels}
    (h : f =ᶠ[𝓝 u] g) : labelJet l f =ᶠ[𝓝 u] labelJet l g := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih] with w hw
    exact DFunLike.congr_fun (EventuallyEq.fderiv_eq (𝕜:=ℝ) hw) p

theorem labelJet_linear (l : List Labels) (L : E →L[ℝ] F) {f : Labels → E}
    {u : Labels} (h : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ f w) :
    labelJet l (L ∘ f) =ᶠ[𝓝 u] L ∘ labelJet l f := by
  induction l with
  | nil => exact EventuallyEq.rfl
  | cons p l ih =>
    filter_upwards [h,eventually_eventually_nhds.mpr ih] with w hw eq
    have d := L.hasFDerivAt.comp w ((labelJet_smooth l hw).differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (d.congr_of_eventuallyEq eq).fderiv p

theorem relativeJet_slice (l : List Labels) {f : Labels × C2 → E} {u : Labels} {x : C2}
    (h : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ f (w,x)) :
    (fun w => relativeJet l f (w,x)) =ᶠ[𝓝 u] labelJet l (fun w => f (w,x)) := by
  induction l with
  | nil => exact EventuallyEq.rfl
  | cons p l ih =>
    filter_upwards [h,eventually_eventually_nhds.mpr ih] with w hw eq
    have d := ((relativeJet_smooth l hw).differentiableAt (by simp)).hasFDerivAt.comp w
      ((hasFDerivAt_id (𝕜:=ℝ) w).prodMk (hasFDerivAt_const x w))
    have e : labelJet l (fun w => f (w,x)) =ᶠ[𝓝 w] (fun w => relativeJet l f (w,x)) :=
      EventuallyEq.symm eq
    exact (DFunLike.congr_fun (d.congr_of_eventuallyEq e).fderiv p).symm

def gramLabelJet (M : Labels → IndependentMarking) (A : Labels → Mat)
    (l : List Labels) (u : Labels) (y : Resolved) (j : Fin 3) :=
  labelJet l (fun w => (M w).axisGram (A w) y j) u

theorem VariationData.gram_label {M : Labels → IndependentMarking} {A : Labels → Mat}
    {T : CorrectionMap} {P : BackgroundScale} {d : ℝ}
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (b : ModeSite) (hb : CommonSite M (closedBall 0 d) b)
    (j : Fin 3) (l : List Labels) {u : Labels} (hu : u ∈ ball (0:Labels) (d/2))
    {x : C2} (hx : x ∈ modeBall) :
    relativeJet l (gramBackground j (b.background M A)) (u,x) =
      Complex.normSq b.i.areaCoefficient • gramLabelJet M A l u (b.point x) j := by
  let f := gramBackground j (b.background M A)
  let g := fun w => (M w).axisGram (A w) (b.point x) j
  let c := Complex.normSq b.i.areaCoefficient
  let L := c • ContinuousLinearMap.id ℝ Period
  have h : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ f (w,x) :=
    Eventually.mono (isOpen_ball.mem_nhds hu) fun w hw =>
      gramBackground_smooth j (data.background_reg hd b (w,x) ⟨hw,hx⟩)
  have e : (fun w => f (w,x)) =ᶠ[𝓝 u] L ∘ g := by
    filter_upwards [isOpen_ball.mem_nhds hu] with w hw
    exact b.axis_balance (hb w (ball_subset_closedBall
      (ball_subset_ball (half_le_self hd.le) hw))) (A w) hx j
  have cp : 0 < c := lt_of_lt_of_le (by norm_num) b.area_bounds.1
  have sg : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ g w := by
    filter_upwards [h,eventually_eventually_nhds.mpr e] with w hw he
    have a : ContDiffAt ℝ ∞ (fun w => f (w,x)) w :=
      hw.comp (f:=fun w => (w,x)) w (contDiffAt_id.prodMk contDiffAt_const)
    apply (a.const_smul c⁻¹).congr_of_eventuallyEq
    filter_upwards [he] with v hv
    change g v = c⁻¹ • f (v,x)
    change f (v,x) = c • g v at hv
    rw [hv,inv_smul_smul₀ cp.ne']
  exact ((relativeJet_slice l h).trans ((labelJet_germ l e).trans
    (labelJet_linear l L sg))).self_of_nhds

end Ricci5.Kummer.Forms.IndependentMarking
