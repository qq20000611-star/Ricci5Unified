import Ricci5.KummerOrbitExceptionalFibreStokes

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


open ContinuousAlternatingMap

theorem fibreMap_smooth : ContDiff ℝ ∞ fibreMap := by
  have e : fibreMap = fun s : ℝ => stretchMap 1 0 + s • normalMap := by
    funext s
    apply ContinuousLinearMap.ext
    rintro ⟨a,b⟩
    simp [fibreMap,normalMap,stretchMap]
  rw [e]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

theorem fibreMap_radius (t : ℝ) (x : C2) : radiusSq (fibreMap t x) = |t| * radiusSq x := by
  obtain ⟨a,b⟩ := x
  simp [radiusSq,fibreMap,stretchMap,mul_assoc]

private theorem insertion_smooth {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y => insertion (normalMap y)) := by
  have h {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : C2 →L[ℝ] E) :
      ContDiff ℝ n T := T.contDiff
  exact h (E:=Two →L[ℝ] Cot) (insertion.comp normalMap)

theorem fibreOne_regular {U : C2 → Two} {t : ℝ} {x : C2}
    (h : ContDiffAt ℝ 2 U (fibreMap t x)) :
    ContDiffAt ℝ 1 (fibreOne U t) x := by
  have d : ContDiffAt ℝ 1 (fun y => insertion (normalMap y)) x :=
    insertion_smooth.contDiffAt
  exact (d.clm_apply ((h.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp x
    (fibreMap t).contDiff.contDiffAt)).clm_comp contDiffAt_const

theorem fibreRate_cont {U : C2 → Two} {p : ℝ × C2}
    (h : ContDiffAt ℝ 2 U (fibreMap p.1 p.2)) :
    ContinuousAt (fun q : ℝ × C2 => dOne (fibreOne U q.1) q.2) p := by
  let F (q : ℝ × C2) := asOne (fibreOne U q.1) q.2
  have s : ContDiffAt ℝ 2 (fun q : ℝ × C2 => fibreMap q.1) p :=
    (fibreMap_smooth.of_le (by simp)).contDiffAt.comp p contDiffAt_fst
  have i : ContDiffAt ℝ 2 (fun q : ℝ × C2 => insertion (normalMap q.2)) p :=
    insertion_smooth.contDiffAt.comp p contDiffAt_snd
  have u : ContDiffAt ℝ 2 (fun q : ℝ × C2 => U (fibreMap q.1 q.2)) p :=
    h.comp p (s.clm_apply contDiffAt_snd)
  have sm : ContDiffAt ℝ 2 F p :=
    (ofSubsingletonLIE (𝕜:=ℝ) (E:=C2) (F:=ℝ) (0:Fin 1)).contDiff.contDiffAt.comp p
      ((i.clm_apply u).clm_comp s)
  let L := ContinuousLinearMap.inr ℝ ℝ C2
  have ct : ContinuousAt (fun q => (alternatizeUncurryFinCLM (n:=1) ℝ C2 ℝ)
      ((fderiv ℝ F q).comp L)) p :=
    (alternatizeUncurryFinCLM (n:=1) ℝ C2 ℝ).continuous.continuousAt.comp
      (((sm.fderiv_right (m:=1) (by norm_num)).continuousAt).clm_comp continuousAt_const)
  apply ct.congr_of_eventuallyEq
  filter_upwards [sm.eventually (by simp)] with q hq
  have e : HasFDerivAt (fun y : C2 => (q.1,y)) L q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id _)
  have df : DifferentiableAt ℝ F q := hq.differentiableAt (by norm_num)
  have dc := df.hasFDerivAt.comp q.2 e
  have r : fderiv ℝ (asOne (fibreOne U q.1)) q.2 = (fderiv ℝ F q).comp L :=
    dc.fderiv
  unfold dOne extDeriv
  rw [r]
  rfl

def fibreTest (M : IndependentMarking) (b : Tip) (s : Bool) (U : C2 → Two)
    (f : ℂ → ℝ) (t : ℝ) (x : C2) :=
  f x.1 * formPfCross (fibrePull U t x) (M.exceptionalSeed b (.cap b s) x)

def fibreRate (M : IndependentMarking) (b : Tip) (s : Bool) (U : C2 → Two)
    (f : ℂ → ℝ) (t : ℝ) (x : C2) :=
  f x.1 * formPfCross (dOne (fibreOne U t) x) (M.exceptionalSeed b (.cap b s) x)

theorem fibre_small (M : IndependentMarking) (b : Tip) {x : C2} {t : ℝ}
    (h : radiusSq x ≤ 2*(M.tip b).scale.S) (ht : |t| ≤ 2) :
    radiusSq (fibreMap t x) < coreRadius^2 := by
  rw [fibreMap_radius]
  have r := mul_le_mul ht h (radiusSq_nonneg x) (by norm_num)
  have k := (M.tip b).scale.fit
  nlinarith only [k, r, core_sq_pos]

theorem fibreTest_integrable (M : IndependentMarking) (b : Tip) (s : Bool)
    {U : C2 → Two} (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    {f : ℂ → ℝ} (hf : Continuous f) (cf : HasCompactSupport f) {t : ℝ} (ht : |t| ≤ 2) :
    Integrable (M.fibreTest b s U f t) windowHaar := by
  have ct : Continuous (M.fibreTest b s U f t) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : radiusSq x ≤ 2*(M.tip b).scale.S
    · have c : ContinuousAt (fibrePull U t) x :=
        (compContinuousLinearMapCLM (fibreMap t)).continuous.continuousAt.comp
          ((hu _ (M.fibre_small b hx ht)).1.continuousAt.comp (fibreMap t).continuous.continuousAt)
      have e := cross_continuous.continuousAt.comp (c.prodMk_nhds
        (M.exceptional_closed b (.cap b s)).1.continuous.continuousAt)
      exact ((hf.comp continuous_fst).continuousAt (x:=x)).mul e
    apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [radiusSq_continuous.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx))]
      with y hy
    simp [fibreTest,M.exceptional_exterior b s hy,cross_zero_right]
  apply ct.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (cf.isCompact.prod
    (isCompact_closedBall (0:ℂ) (2*(M.tip b).scale.S)))
  rintro ⟨z,w⟩ hw
  by_cases hz : z ∈ tsupport f
  · have a : 2*(M.tip b).scale.S < ‖w‖ := lt_of_not_ge fun l =>
      hw ⟨hz,mem_closedBall_zero_iff.mpr l⟩
    simp [fibreTest,M.exceptional_fibre_support b s z w a,cross_zero_right]
  · simp [fibreTest,image_eq_zero_of_notMem_tsupport hz]

theorem fibreRate_joint (M : IndependentMarking) (b : Tip) (s : Bool)
    {U : C2 → Two} (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    {f : ℂ → ℝ} (hf : Continuous f) (p : ℝ × C2) (ht : |p.1| ≤ 2) :
    ContinuousAt (Function.uncurry (M.fibreRate b s U f)) p := by
  by_cases hx : radiusSq p.2 ≤ 2*(M.tip b).scale.S
  · have c := fibreRate_cont (p:=p) (hu _ (M.fibre_small b hx ht)).1
    have e := cross_continuous.continuousAt.comp (c.prodMk_nhds
      ((M.exceptional_closed b (.cap b s)).1.continuous.comp continuous_snd).continuousAt)
    exact ((hf.comp (continuous_fst.comp continuous_snd)).continuousAt (x:=p)).mul e
  apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(radiusSq_continuous.comp continuous_snd).continuousAt.eventually
    (lt_mem_nhds (lt_of_not_ge hx))] with y hy
  simp [Function.uncurry,fibreRate,M.exceptional_exterior b s hy,cross_zero_right]

theorem fibreTest_derivative (M : IndependentMarking) (b : Tip) (s : Bool)
    {U : C2 → Two} (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    (f : ℂ → ℝ) (x : C2) {t : ℝ} (ht : |t| ≤ 2) :
    HasDerivAt (fun r => M.fibreTest b s U f r x) (M.fibreRate b s U f t x) t := by
  by_cases hx : radiusSq x ≤ 2*(M.tip b).scale.S
  · have h := hu _ (M.fibre_small b hx ht)
    have a := fibrePull_deriv (h.1.differentiableAt (by norm_num)) h.2
    have d := (crossFunctional (M.exceptionalSeed b (.cap b s) x)).hasFDerivAt.comp_hasDerivAt t a
    simpa only [Function.comp_def,crossFunctional_apply,fibreRate,fibreTest] using d.const_mul (f x.1)
  simp only [fibreRate,fibreTest,M.exceptional_exterior b s (lt_of_not_ge hx),cross_zero_right,mul_zero]
  exact hasDerivAt_const _ _

theorem fibreTest_integral_derivative (M : IndependentMarking) (b : Tip) (s : Bool)
    {U : C2 → Two} (hu : ∀ x, radiusSq x < coreRadius^2 → Mode.ClosedTwoAt U x)
    {f : ℂ → ℝ} (hf : Continuous f) (cf : HasCompactSupport f) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => ∫ x, M.fibreTest b s U f r x ∂windowHaar)
      (∫ x, M.fibreRate b s U f t x ∂windowHaar) t := by
  let S := tsupport f ×ˢ closedBall (0:ℂ) (2*(M.tip b).scale.S)
  have hk : IsCompact S := cf.isCompact.prod (isCompact_closedBall _ _)
  let g := M.fibreRate b s U f
  have cg : ContinuousOn (Function.uncurry g) (Icc (-2:ℝ) 2 ×ˢ S) := fun p hp =>
    (M.fibreRate_joint b s hu hf p (abs_le.mpr hp.1)).continuousWithinAt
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
    · have a : 2*(M.tip b).scale.S < ‖w‖ := lt_of_not_ge fun l =>
        hx ⟨hz,mem_closedBall_zero_iff.mpr l⟩
      simp [g,fibreRate,M.exceptional_fibre_support b s z w a,cross_zero_right]
    · simp [g,fibreRate,image_eq_zero_of_notMem_tsupport hz]
  have nh : Ioo (-2:ℝ) 2 ∈ 𝓝 t := Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have at2 : |t| ≤ 2 := abs_le.mpr (Ioo_subset_Icc_self (mem_of_mem_nhds nh))
  have ct : Continuous (g t) := continuous_iff_continuousAt.mpr fun x =>
    (M.fibreRate_joint b s hu hf (t,x) at2).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=windowHaar)
    (F:=M.fibreTest b s U f) (F':=g) nh
    (Eventually.mono nh fun r hr => (M.fibreTest_integrable b s hu hf cf
      (abs_le.mpr (Ioo_subset_Icc_self hr))).aestronglyMeasurable)
    (M.fibreTest_integrable b s hu hf cf at2) ct.aestronglyMeasurable
    (ae_of_all _ bnd) it (ae_of_all _ fun x r hr =>
      M.fibreTest_derivative b s hu f x (abs_le.mpr (Ioo_subset_Icc_self hr)))).2

end Ricci5.Kummer.Forms.IndependentMarking
