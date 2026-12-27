import Ricci5.KummerOrbitExceptionalFibreChange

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


def partitionFlux (a : One C2 ℝ) (f : ℂ → ℝ) (x : C2) :=
  simpleTwo (fderiv ℝ (fun y : C2 => f y.1) x) (a x)

theorem flux_cut {a : One C2 ℝ} {f : ℂ → ℝ} {x : C2}
    (hf : ContDiff ℝ 1 f) (da : DifferentiableAt ℝ a x) :
    dOne (fun y : C2 => f y.1 • a y) x = f x.1 • dOne a x + partitionFlux a f x := by
  let χ := fun y : C2 => f y.1
  have hc : DifferentiableAt ℝ χ x := (hf.comp contDiff_fst).differentiable (by simp) x
  change dOne (χ • a) x = χ x • dOne a x + simpleTwo (fderiv ℝ χ x) (a x)
  ext t
  have ht : t = ![t 0,t 1] := by funext j; fin_cases j <;> rfl
  rw [ht,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    dOne_apply (hc.smul da),dOne_apply da,simpleTwo_eval,fderiv_smul hc da]
  simp
  ring

theorem flux_change {U V : C2 → Two} (h : CapCompatible U V) {t : ℝ} (ht : |t| ≤ 1)
    {f g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (fg : ∀ z ≠ 0, f z + g (invPlane z) = 1)
    {x : C2} (hx : x.1 ≠ 0) (r : radiusSq x < coreRadius^2) (v w : C2) :
    partitionFlux (fibreOne U t) f x ![v,w] =
      (-partitionFlux (fibreOne V t) g (affineChange x))
        ![fderiv ℝ affineChange x v,fderiv ℝ affineChange x w] := by
  let G := fun y : C2 => g y.1
  have eq : (fun y : C2 => f y.1) =ᶠ[𝓝 x] fun y => 1 - (G ∘ affineChange) y := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hx] with y hy
    exact eq_sub_of_add_eq (fg _ hy)
  have d : DifferentiableAt ℝ affineChange x :=
    ((affineChange_analytic hx).restrict_scalars ℝ).differentiableAt (by simp)
  have k : DifferentiableAt ℝ G (affineChange x) := (hg.comp contDiff_fst).differentiable (by simp) _
  simp only [partitionFlux,ContinuousAlternatingMap.neg_apply,simpleTwo_eval,eq.fderiv_eq,
    fderiv_const_sub,fderiv_comp x k d,_root_.neg_apply,
    ContinuousLinearMap.comp_apply,fibreOne_change h ht hx r]
  unfold G
  ring

theorem fibreRate_integrable (M : IndependentMarking) (b : Tip) (s : Bool)
    {U : C2 → Two} (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    {f : ℂ → ℝ} (hf : Continuous f) (cf : HasCompactSupport f) {t : ℝ} (ht : |t| ≤ 2) :
    Integrable (M.fibreRate b s U f t) windowHaar := by
  have ct : Continuous (M.fibreRate b s U f t) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have k : ContinuousAt (fun y : C2 => (t,y)) x := continuousAt_const.prodMk_nhds continuousAt_id
    exact (M.fibreRate_joint b s hu hf (t,x) ht).comp k
  apply ct.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (cf.isCompact.prod
    (isCompact_closedBall (0:ℂ) (2*(M.tip b).scale.S)))
  rintro ⟨z,w⟩ hw
  by_cases hz : z ∈ tsupport f
  · have a : 2*(M.tip b).scale.S < ‖w‖ := lt_of_not_ge fun l =>
      hw ⟨hz,mem_closedBall_zero_iff.mpr l⟩
    simp [fibreRate,M.exceptional_fibre_support b s z w a,cross_zero_right]
  · simp [fibreRate,image_eq_zero_of_notMem_tsupport hz]


def fluxPair (M : IndependentMarking) (b : Tip) (s : Bool) (a : One C2 ℝ) (f : ℂ → ℝ) (x : C2) :=
  formPfCross (partitionFlux a f x) (M.exceptionalSeed b (.cap b s) x)

theorem seed_core (M : IndependentMarking) (b : Tip) {x : C2}
    (h : radiusSq x ≤ 2*(M.tip b).scale.S) : radiusSq x < coreRadius^2 := by
  have r := M.fibre_small b h (t:=1) (by norm_num)
  simpa [fibreMap_radius] using r

theorem flux_integral (M : IndependentMarking) (b : Tip) (s : Bool)
    {U : C2 → Two} (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f) {t : ℝ} (ht : |t| ≤ 1) :
    (∫ x, M.fluxPair b s (fibreOne U t) f x ∂windowHaar) =
      -(∫ x, M.fibreRate b s U f t x ∂windowHaar) := by
  have ha : ∀ x, radiusSq x < coreRadius^2 → ContDiffAt ℝ 1 (fibreOne U t) x := by
    intro x hx
    apply fibreOne_regular
    apply (hu _ _).1
    rw [fibreMap_radius]
    exact (mul_le_of_le_one_left (radiusSq_nonneg x) ht).trans_lt hx
  obtain ⟨hi,hz⟩ := M.exceptional_chart_stokes b s ha hf cf
  have e := integral_sub hi (M.fibreRate_integrable b s hu hf.continuous cf (ht.trans (by norm_num)))
  rw [hz,zero_sub] at e
  rw [←e]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : radiusSq x ≤ 2*(M.tip b).scale.S
  · unfold fibreRate fluxPair
    rw [flux_cut hf ((ha x (M.seed_core b h)).differentiableAt (by simp)),
      ←crossFunctional_apply,←crossFunctional_apply,map_add,map_smul]
    simp [crossFunctional_apply]
  simp [fluxPair,fibreRate,M.exceptional_exterior b s (lt_of_not_ge h),cross_zero_right]

theorem flux_cancel (M : IndependentMarking) (b : Tip) (s : Bool)
    {U V : C2 → Two} (h : CapCompatible U V) {t : ℝ} (ht : |t| ≤ 1)
    {f g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (fg : ∀ z ≠ 0, f z + g (invPlane z) = 1) :
    (∫ x, M.fluxPair b s (fibreOne U t) f x ∂windowHaar) =
      -(∫ x, M.fluxPair b (!s) (fibreOne V t) g x ∂windowHaar) := by
  rw [←affine_integral (M.fluxPair b (!s) (fibreOne V t) g),←integral_neg]
  apply integral_congr_ae
  filter_upwards [axes_null] with x hx
  by_cases r : radiusSq x ≤ 2*(M.tip b).scale.S
  · unfold fluxPair
    rw [cross_transform (flux_change h ht hg fg hx.1 (M.seed_core b r))
      (M.seed_affine_regular b s hx.1 hx.2),affine_real_det hx.1,one_mul,
      ←crossFunctional_apply,map_neg,crossFunctional_apply]
  have q : 2*(M.tip b).scale.S < radiusSq (affineChange x) := by
    rw [radiusSq_change hx.1]
    exact lt_of_not_ge r
  simp [fluxPair,M.exceptional_exterior b s (lt_of_not_ge r),
    M.exceptional_exterior b (!s) q,cross_zero_right]


theorem fibre_homotopy (M : IndependentMarking) (b : Tip) (s : Bool)
    {U V : C2 → Two} (h : CapCompatible U V)
    (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    (hv : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt V x)
    {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (cg : HasCompactSupport g) (fg : ∀ z ≠ 0, f z + g (invPlane z) = 1) :
    let F := fun t => (∫ x, M.fibreTest b s U f t x ∂windowHaar) +
      (∫ x, M.fibreTest b (!s) V g t x ∂windowHaar)
    F 1 = F 0 := by
  intro F
  have d : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    have p : |t| ≤ 1 := by rw [abs_of_nonneg ht.1];exact ht.2
    have e := M.flux_cancel b s h p hg fg
    rw [M.flux_integral b s hu hf cf p,M.flux_integral b (!s) hv hg cg p,neg_neg] at e
    have a := (M.fibreTest_integral_derivative b s hu hf.continuous cf ht).add
      (M.fibreTest_integral_derivative b (!s) hv hg.continuous cg ht)
    rw [←e,add_neg_cancel] at a
    exact a
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) zero_lt_one
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => d t (Ioo_subset_Icc_self ht))
  simpa [sub_eq_zero] using e.symm

end Ricci5.Kummer.Forms.IndependentMarking
