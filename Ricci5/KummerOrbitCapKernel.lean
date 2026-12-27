import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitCompactCapStokes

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


/-- A closed two-form supported inside the core in both affine charts. -/
structure CapKernel where
  W : Bool → C2 → Two
  S : ℝ
  fit : 2*S < (coreRadius/2)^2
  closed : ∀ s, ContDiff ℝ ∞ (W s) ∧ extDeriv (W s) = 0
  exceptional_exterior : ∀ s {x : C2}, 2*S < radiusSq x → W s x = 0
  seed_affine_regular : ∀ s {x : C2}, x.1 ≠ 0 → x.2 ≠ 0 → ∀ v w : C2,
    W s x ![v,w] = W (!s) (affineChange x) ![fderiv ℝ affineChange x v,fderiv ℝ affineChange x w]

namespace CapKernel

def fibreFactor (M : CapKernel) (s : Bool) : ℝ :=
  (Measure.addHaarScalarFactor windowHaar ((volume : Measure ℂ).prod volume) : ℝ) *
    fibreMass (M.W s) 0

theorem exceptional_fibre_support (M : CapKernel) (s : Bool)
    (z w : ℂ) (h : 2*M.S < ‖w‖) :
    M.W s (z,w) = 0 := by
  apply M.exceptional_exterior
  exact h.trans_le (le_mul_of_one_le_right (norm_nonneg w)
    (le_add_of_nonneg_right (Complex.normSq_nonneg z)))

theorem exceptional_fibre_constant (M : CapKernel) (s : Bool) (z : ℂ) :
    fibreMass (M.W s) z = fibreMass (M.W s) 0 :=
  fibreMass_constant (M.closed s).1 (M.closed s).2
    (M.exceptional_fibre_support s) z

theorem exceptional_chart_stokes (M : CapKernel) (s : Bool)
    {a : One C2 ℝ} (ha : ∀ x : C2, radiusSq x < coreRadius^2 → ContDiffAt ℝ 1 a x)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f) :
    let u := fun x : C2 => f x.1 • a x
    Integrable (fun x => formPfCross (dOne u x) (M.W s x)) windowHaar ∧
    (∫ x, formPfCross (dOne u x) (M.W s x) ∂windowHaar) = 0 := by
  intro u
  let R := coreRadius^2/2
  have lo : 2*M.S < R := M.fit.trans (by unfold R; core_bound)
  have hi : R < coreRadius^2 := by unfold R; core_bound
  let T := (R + coreRadius^2)/2
  have rt : R < T := by unfold T; linarith
  have tc : T < coreRadius^2 := by unfold T; linarith
  obtain ⟨χ,sm,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n:=(⊤ : ℕ∞))
    (isOpen_lt radiusSq_continuous (continuous_const (y:=T)))
    (isClosed_le radiusSq_continuous (continuous_const (y:=R)))
    (fun _ hx => lt_of_le_of_lt hx rt)
  let v := fun x => χ x • u x
  have sv : ContDiff ℝ 1 v := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : radiusSq x < coreRadius^2
    · exact (sm.of_le (by simp)).contDiffAt.smul ((hf.comp contDiff_fst).contDiffAt.smul (ha x hx))
    apply (contDiffAt_const (c:=(0:Cot))).congr_of_eventuallyEq
    filter_upwards [radiusSq_continuous.continuousAt.eventually
      (lt_mem_nhds (tc.trans_le (le_of_not_gt hx)))] with y hy
    have z : χ y = 0 := notMem_support.mp (by rw [supp];exact not_lt.mpr (le_of_lt hy))
    simp [v,z]
  have cv : HasCompactSupport v := by
    apply HasCompactSupport.intro (cf.isCompact.prod (isCompact_closedBall (0:ℂ) T))
    rintro ⟨z,w⟩ h
    by_cases hz : z ∈ tsupport f
    · have r : T < ‖w‖ := lt_of_not_ge fun l => h ⟨hz,mem_closedBall_zero_iff.mpr l⟩
      have l : T < radiusSq (z,w) := r.trans_le (le_mul_of_one_le_right (norm_nonneg w)
        (le_add_of_nonneg_right (Complex.normSq_nonneg z)))
      have e : χ (z,w) = 0 := notMem_support.mp (by rw [supp];exact not_lt.mpr l.le)
      simp [v,e]
    · simp [v,u,image_eq_zero_of_notMem_tsupport hz]
  have eq : (fun x => formPfCross (dOne u x) (M.W s x)) =
      fun x => formPfCross (dOne v x) (M.W s x) := by
    funext x
    by_cases hx : 2*M.S < radiusSq x
    · rw [M.exceptional_exterior s hx,cross_zero_right,cross_zero_right]
    have e : v =ᶠ[𝓝 x] u := by
      filter_upwards [radiusSq_continuous.continuousAt.eventually
        (gt_mem_nhds ((le_of_not_gt hx).trans_lt lo))] with y hy
      rw [show v y = χ y • u y from rfl,(one y).mp (le_of_lt hy),one_smul]
    rw [(dOne_germ e).self_of_nhds]
  rw [eq]
  exact compact_cap_stokes windowHaar sv cv (M.closed s).1 (M.closed s).2


open ContinuousAlternatingMap

def fibreTest (M : CapKernel) (s : Bool) (U : C2 → Two)
    (f : ℂ → ℝ) (t : ℝ) (x : C2) :=
  f x.1 * formPfCross (fibrePull U t x) (M.W s x)

def fibreRate (M : CapKernel) (s : Bool) (U : C2 → Two)
    (f : ℂ → ℝ) (t : ℝ) (x : C2) :=
  f x.1 * formPfCross (dOne (fibreOne U t) x) (M.W s x)

theorem fibre_small (M : CapKernel) {x : C2} {t : ℝ}
    (h : radiusSq x ≤ 2*M.S) (ht : |t| ≤ 2) :
    radiusSq (fibreMap t x) < coreRadius^2 := by
  rw [fibreMap_radius]
  have r := mul_le_mul ht h (radiusSq_nonneg x) (by norm_num)
  have k := M.fit
  nlinarith only [k, r, core_sq_pos]

theorem fibreTest_integrable (M : CapKernel) (s : Bool)
    {U : C2 → Two} (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    {f : ℂ → ℝ} (hf : Continuous f) (cf : HasCompactSupport f) {t : ℝ} (ht : |t| ≤ 2) :
    Integrable (M.fibreTest s U f t) windowHaar := by
  have ct : Continuous (M.fibreTest s U f t) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : radiusSq x ≤ 2*M.S
    · have c : ContinuousAt (fibrePull U t) x :=
        (compContinuousLinearMapCLM (fibreMap t)).continuous.continuousAt.comp
          ((hu _ (M.fibre_small hx ht)).1.continuousAt.comp (fibreMap t).continuous.continuousAt)
      have e := cross_continuous.continuousAt.comp (c.prodMk_nhds
        (M.closed s).1.continuous.continuousAt)
      exact ((hf.comp continuous_fst).continuousAt (x:=x)).mul e
    apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [radiusSq_continuous.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx))]
      with y hy
    simp [fibreTest,M.exceptional_exterior s hy,cross_zero_right]
  apply ct.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (cf.isCompact.prod
    (isCompact_closedBall (0:ℂ) (2*M.S)))
  rintro ⟨z,w⟩ hw
  by_cases hz : z ∈ tsupport f
  · have a : 2*M.S < ‖w‖ := lt_of_not_ge fun l =>
      hw ⟨hz,mem_closedBall_zero_iff.mpr l⟩
    simp [fibreTest,M.exceptional_fibre_support s z w a,cross_zero_right]
  · simp [fibreTest,image_eq_zero_of_notMem_tsupport hz]

theorem fibreRate_joint (M : CapKernel) (s : Bool)
    {U : C2 → Two} (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    {f : ℂ → ℝ} (hf : Continuous f) (p : ℝ × C2) (ht : |p.1| ≤ 2) :
    ContinuousAt (Function.uncurry (M.fibreRate s U f)) p := by
  by_cases hx : radiusSq p.2 ≤ 2*M.S
  · have c := fibreRate_cont (p:=p) (hu _ (M.fibre_small hx ht)).1
    have e := cross_continuous.continuousAt.comp (c.prodMk_nhds
      ((M.closed s).1.continuous.comp continuous_snd).continuousAt)
    exact ((hf.comp (continuous_fst.comp continuous_snd)).continuousAt (x:=p)).mul e
  apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(radiusSq_continuous.comp continuous_snd).continuousAt.eventually
    (lt_mem_nhds (lt_of_not_ge hx))] with y hy
  simp [Function.uncurry,fibreRate,M.exceptional_exterior s hy,cross_zero_right]

theorem fibreTest_derivative (M : CapKernel) (s : Bool)
    {U : C2 → Two} (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    (f : ℂ → ℝ) (x : C2) {t : ℝ} (ht : |t| ≤ 2) :
    HasDerivAt (fun r => M.fibreTest s U f r x) (M.fibreRate s U f t x) t := by
  by_cases hx : radiusSq x ≤ 2*M.S
  · have h := hu _ (M.fibre_small hx ht)
    have a := fibrePull_deriv (h.1.differentiableAt (by norm_num)) h.2
    have d := (crossFunctional (M.W s x)).hasFDerivAt.comp_hasDerivAt t a
    simpa only [Function.comp_def,crossFunctional_apply,fibreRate,fibreTest] using d.const_mul (f x.1)
  simp only [fibreRate,fibreTest,M.exceptional_exterior s (lt_of_not_ge hx),cross_zero_right,mul_zero]
  exact hasDerivAt_const _ _

theorem fibreTest_integral_derivative (M : CapKernel) (s : Bool)
    {U : C2 → Two} (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    {f : ℂ → ℝ} (hf : Continuous f) (cf : HasCompactSupport f) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => ∫ x, M.fibreTest s U f r x ∂windowHaar)
      (∫ x, M.fibreRate s U f t x ∂windowHaar) t := by
  let S := tsupport f ×ˢ closedBall (0:ℂ) (2*M.S)
  have hk : IsCompact S := cf.isCompact.prod (isCompact_closedBall _ _)
  let g := M.fibreRate s U f
  have cg : ContinuousOn (Function.uncurry g) (Icc (-2:ℝ) 2 ×ˢ S) := fun p hp =>
    (M.fibreRate_joint s hu hf p (abs_le.mpr hp.1)).continuousWithinAt
  obtain ⟨C,bd⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn cg
  have it : Integrable (S.indicator (fun _ => C)) windowHaar :=
    (integrable_indicator_iff hk.measurableSet).mpr
      (continuous_const.continuousOn.integrableOn_compact hk)
  have bnd (x : C2) (r : ℝ) (hr : r ∈ Ioo (-2:ℝ) 2) :
      ‖g r x‖ ≤ S.indicator (fun _ => C) x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact bd (r,x) ⟨Ioo_subset_Icc_self hr,hx⟩
    rw [indicator_of_notMem hx]
    obtain ⟨z,w⟩ := x
    by_cases hz : z ∈ tsupport f
    · have a : 2*M.S < ‖w‖ := lt_of_not_ge fun l =>
        hx ⟨hz,mem_closedBall_zero_iff.mpr l⟩
      simp [g,fibreRate,M.exceptional_fibre_support s z w a,cross_zero_right]
    · simp [g,fibreRate,image_eq_zero_of_notMem_tsupport hz]
  have nh : Ioo (-2:ℝ) 2 ∈ 𝓝 t := Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have at2 : |t| ≤ 2 := abs_le.mpr (Ioo_subset_Icc_self (mem_of_mem_nhds nh))
  have ct : Continuous (g t) := continuous_iff_continuousAt.mpr fun x =>
    (M.fibreRate_joint s hu hf (t,x) at2).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=windowHaar)
    (F:=M.fibreTest s U f) (F':=g) nh
    (Eventually.mono nh fun r hr => (M.fibreTest_integrable s hu hf cf
      (abs_le.mpr (Ioo_subset_Icc_self hr))).aestronglyMeasurable)
    (M.fibreTest_integrable s hu hf cf at2) ct.aestronglyMeasurable
    (ae_of_all _ bnd) it (ae_of_all _ fun x r hr =>
      M.fibreTest_derivative s hu f x (abs_le.mpr (Ioo_subset_Icc_self hr)))).2

theorem fibreRate_integrable (M : CapKernel) (s : Bool)
    {U : C2 → Two} (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    {f : ℂ → ℝ} (hf : Continuous f) (cf : HasCompactSupport f) {t : ℝ} (ht : |t| ≤ 2) :
    Integrable (M.fibreRate s U f t) windowHaar := by
  have ct : Continuous (M.fibreRate s U f t) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have k : ContinuousAt (fun y : C2 => (t,y)) x := continuousAt_const.prodMk_nhds continuousAt_id
    exact (M.fibreRate_joint s hu hf (t,x) ht).comp k
  apply ct.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (cf.isCompact.prod
    (isCompact_closedBall (0:ℂ) (2*M.S)))
  rintro ⟨z,w⟩ hw
  by_cases hz : z ∈ tsupport f
  · have a : 2*M.S < ‖w‖ := lt_of_not_ge fun l =>
      hw ⟨hz,mem_closedBall_zero_iff.mpr l⟩
    simp [fibreRate,M.exceptional_fibre_support s z w a,cross_zero_right]
  · simp [fibreRate,image_eq_zero_of_notMem_tsupport hz]


def fluxPair (M : CapKernel) (s : Bool) (a : One C2 ℝ) (f : ℂ → ℝ) (x : C2) :=
  formPfCross (partitionFlux a f x) (M.W s x)

theorem seed_core (M : CapKernel) {x : C2}
    (h : radiusSq x ≤ 2*M.S) : radiusSq x < coreRadius^2 := by
  have r := M.fibre_small h (t:=1) (by norm_num)
  simpa [fibreMap_radius] using r

theorem flux_integral (M : CapKernel) (s : Bool)
    {U : C2 → Two} (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f) {t : ℝ} (ht : |t| ≤ 1) :
    (∫ x, M.fluxPair s (fibreOne U t) f x ∂windowHaar) =
      -(∫ x, M.fibreRate s U f t x ∂windowHaar) := by
  have ha : ∀ x, radiusSq x < coreRadius^2 → ContDiffAt ℝ 1 (fibreOne U t) x := by
    intro x hx
    apply fibreOne_regular
    apply (hu _ _).1
    rw [fibreMap_radius]
    exact (mul_le_of_le_one_left (radiusSq_nonneg x) ht).trans_lt hx
  obtain ⟨hi,hz⟩ := M.exceptional_chart_stokes s ha hf cf
  have e := integral_sub hi (M.fibreRate_integrable s hu hf.continuous cf (ht.trans (by norm_num)))
  rw [hz,zero_sub] at e
  rw [←e]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : radiusSq x ≤ 2*M.S
  · unfold fibreRate fluxPair
    rw [flux_cut hf ((ha x (M.seed_core h)).differentiableAt (by simp)),
      ←crossFunctional_apply,←crossFunctional_apply,map_add,map_smul]
    simp [crossFunctional_apply]
  simp [fluxPair,fibreRate,M.exceptional_exterior s (lt_of_not_ge h),cross_zero_right]

theorem flux_cancel (M : CapKernel) (s : Bool)
    {U V : C2 → Two} (h : CapCompatible U V) {t : ℝ} (ht : |t| ≤ 1)
    {f g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (fg : ∀ z ≠ 0, f z + g (invPlane z) = 1) :
    (∫ x, M.fluxPair s (fibreOne U t) f x ∂windowHaar) =
      -(∫ x, M.fluxPair (!s) (fibreOne V t) g x ∂windowHaar) := by
  rw [←affine_integral (M.fluxPair (!s) (fibreOne V t) g),←integral_neg]
  apply integral_congr_ae
  filter_upwards [axes_null] with x hx
  by_cases r : radiusSq x ≤ 2*M.S
  · unfold fluxPair
    rw [cross_transform (flux_change h ht hg fg hx.1 (M.seed_core r))
      (M.seed_affine_regular s hx.1 hx.2),affine_real_det hx.1,one_mul,
      ←crossFunctional_apply,map_neg,crossFunctional_apply]
  have q : 2*M.S < radiusSq (affineChange x) := by
    rw [radiusSq_change hx.1]
    exact lt_of_not_ge r
  simp [fluxPair,M.exceptional_exterior s (lt_of_not_ge r),
    M.exceptional_exterior (!s) q,cross_zero_right]


theorem fibre_homotopy (M : CapKernel) (s : Bool)
    {U V : C2 → Two} (h : CapCompatible U V)
    (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    (hv : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt V x)
    {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (cg : HasCompactSupport g) (fg : ∀ z ≠ 0, f z + g (invPlane z) = 1) :
    let F := fun t => (∫ x, M.fibreTest s U f t x ∂windowHaar) +
      (∫ x, M.fibreTest (!s) V g t x ∂windowHaar)
    F 1 = F 0 := by
  intro F
  have d : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    have p : |t| ≤ 1 := by rw [abs_of_nonneg ht.1];exact ht.2
    have e := M.flux_cancel s h p hg fg
    rw [M.flux_integral s hu hf cf p,M.flux_integral (!s) hv hg cg p,neg_neg] at e
    have a := (M.fibreTest_integral_derivative s hu hf.continuous cf ht).add
      (M.fibreTest_integral_derivative (!s) hv hg.continuous cg ht)
    rw [←e,add_neg_cancel] at a
    exact a
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) zero_lt_one
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => d t (Ioo_subset_Icc_self ht))
  simpa [sub_eq_zero] using e.symm

def capDensity (M : CapKernel) (s : Bool) (U : C2 → Two) (x : C2) :=
  formPfCross (U x) (M.W s x)

theorem cap_partition (M : CapKernel) (s : Bool)
    {U V : C2 → Two} (h : CapCompatible U V)
    (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    (hv : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt V x)
    {f g : ℂ → ℝ} (hf : Continuous f) (cf : HasCompactSupport f)
    (hg : Continuous g) (cg : HasCompactSupport g) (fg : ∀ z ≠ 0, f z + g (invPlane z) = 1)
    {t : ℝ} (ht : |t| ≤ 1) :
    Integrable (M.capDensity s (fibrePull U t)) windowHaar ∧
    (∫ x, M.capDensity s (fibrePull U t) x ∂windowHaar) =
      (∫ x, M.fibreTest s U f t x ∂windowHaar) +
      (∫ x, M.fibreTest (!s) V g t x ∂windowHaar) := by
  have ht' := ht.trans (by norm_num : (1:ℝ) ≤ 2)
  have i := M.fibreTest_integrable s hu hf cf ht'
  have j := affine_integrable (M.fibreTest_integrable (!s) hv hg cg ht')
  have e : M.capDensity s (fibrePull U t) =ᵐ[windowHaar]
      fun x => M.fibreTest s U f t x + M.fibreTest (!s) V g t (affineChange x) := by
    filter_upwards [axes_null] with x hx
    by_cases r : radiusSq x ≤ 2*M.S
    · have a : (fibreMap t x).1 ≠ 0 := by simpa [fibreMap,stretchMap] using hx.1
      have d := ((affineChange_analytic a).restrict_scalars ℝ).differentiableAt (by simp)
      have k := ((affineChange_analytic hx.1).restrict_scalars ℝ).differentiableAt (by simp)
      have p (v w : C2) : fibrePull U t x ![v,w] = fibrePull V t (affineChange x)
          ![fderiv ℝ affineChange x v,fderiv ℝ affineChange x w] := by
        have q := congrArg (fun F : C2 → C2 => fderiv ℝ F x)
          (show affineChange ∘ fibreMap t = fibreMap t ∘ affineChange from funext (fibre_change t))
        rw [fderiv_comp x d (fibreMap t).differentiableAt,
          fderiv_comp x (fibreMap t).differentiableAt k,ContinuousLinearMap.fderiv,
          ContinuousLinearMap.fderiv] at q
        simp only [fibrePull_apply,h _ a (M.fibre_small r ht'),fibre_change,
          ←ContinuousLinearMap.comp_apply,q]
      have u := cross_transform p (M.seed_affine_regular s hx.1 hx.2)
      rw [affine_real_det hx.1,one_mul] at u
      unfold capDensity fibreTest
      rw [u,←add_mul,show f x.1 + g (affineChange x).1 = 1 from fg _ hx.1,one_mul]
    have q : 2*M.S < radiusSq (affineChange x) := by
      rw [radiusSq_change hx.1]
      exact lt_of_not_ge r
    simp [capDensity,fibreTest,M.exceptional_exterior s (lt_of_not_ge r),
      M.exceptional_exterior (!s) q,cross_zero_right]
  refine ⟨(i.add j).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_add i j,affine_integral]



theorem exceptional_local_dual (M : CapKernel) (s : Bool)
    {U V : C2 → Two} (h : CapCompatible U V)
    (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    (hv : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt V x) :
    Integrable (M.capDensity s U) windowHaar ∧
    (∫ x, M.capDensity s U x ∂windowHaar) = M.fibreFactor s * ∫ z, boltTrace U z := by
  obtain ⟨f,g,hf,cf,hg,cg,fg⟩ := plane_partition
  have p (t : ℝ) := M.cap_partition s h hu hv hf.continuous cf hg.continuous cg fg (t:=t)
  obtain ⟨i,e⟩ := p (t:=1) (by norm_num)
  obtain ⟨j,k⟩ := p (t:=0) (by norm_num)
  have a : fibrePull U 1 = U := by
    have id1 (x : C2) : fibreMap 1 x = x := by simp [fibreMap,stretchMap]
    funext x
    ext v
    simp [fibrePull,id1,Function.comp_def]
  rw [a] at i e
  refine ⟨i,?_⟩
  have step := M.fibre_homotopy s h hu hv (hf.of_le (by simp)) cf (hg.of_le (by simp)) cg fg
  dsimp only at step
  rw [e,step,←k]
  let G := M.capDensity s (fibrePull U 0)
  have ig : Integrable G ((volume : Measure ℂ).prod volume) := by
    rw [Measure.isAddLeftInvariant_eq_smul ((volume : Measure ℂ).prod volume) windowHaar]
    exact j.smul_measure_nnreal
  rw [Measure.isAddLeftInvariant_eq_smul windowHaar ((volume : Measure ℂ).prod volume),
    integral_smul_nnreal_measure,integral_prod _ ig]
  have r (z : ℂ) : (∫ w : ℂ, M.capDensity s (fibrePull U 0) (z,w)) =
      boltTrace U z * fibreMass (M.W s) 0 := by
    simp only [capDensity,fibrePull_zero_cross,integral_const_mul]
    exact congrArg (boltTrace U z * ·) (M.exceptional_fibre_constant s z)
  unfold G
  simp_rw [r]
  rw [integral_mul_const,fibreFactor,NNReal.smul_def,smul_eq_mul]
  ring


end CapKernel

end Ricci5.Kummer.Forms.IndependentMarking
