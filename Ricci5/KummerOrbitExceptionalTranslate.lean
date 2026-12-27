import Ricci5.KummerOrbitExceptionalTraceIntegral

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

variable {U V : PairField C2}

theorem translated_contraction (h : ∀ x, LocallyExact U x) (v z x : C2) :
    dOne (fun y => insertDir v (bundled U (y+z))) x = fderiv ℝ (bundled U) (x+z) v := by
  let a := insertDir v ∘ bundled U
  have d : DifferentiableAt ℝ (bundled U) (x+z) := (h _).smooth.differentiableAt (by simp)
  have da : DifferentiableAt ℝ a (x+z) := (insertDir v).differentiableAt.comp _ d
  let f := fun y : C2 => y + z
  have df : DifferentiableAt ℝ f x := differentiableAt_id.add_const _
  have e : fderiv ℝ (a ∘ f) x = fderiv ℝ a (x+z) := by
    rw [fderiv_comp x da df]
    unfold f
    rw [fderiv_add_const,fderiv_fun_id]
    rfl
  change dOne (a ∘ f) x = _
  rw [←cartan2 d (h _).closed]
  change _ = dOne a (x+z)
  ext w
  rw [show w = ![w 0,w 1] by funext i;fin_cases i <;> rfl,
    dOne_apply (da.comp x df),dOne_apply da,e]

theorem translated_stokes (h : ∀ x, LocallyExact U x) (k : ∀ x, LocallyExact V x)
    (cp : HasCompactSupport (bundled U)) (v z : C2) :
    (∫ x, formPfCross (fderiv ℝ (bundled U) (x+z) v) (bundled V x) ∂windowHaar) = 0 := by
  let a := fun y => insertDir v (bundled U (y+z))
  have c : HasCompactSupport a :=
    (cp.comp_homeomorph (Homeomorph.addRight z)).comp_left (map_zero (insertDir v))
  have sm : ContDiff ℝ ∞ (bundled U) := contDiff_iff_contDiffAt.mpr fun x => (h x).smooth
  have s : ContDiff ℝ ∞ a := (insertDir v).contDiff.comp (sm.comp (contDiff_id.add contDiff_const))
  have e := (integral_closed_mixed windowHaar s c k).2
  unfold a at e
  simp_rw [translated_contraction h] at e
  exact e

def crossFunctional (Y : Two) : Two →L[ℝ] ℝ :=
  (2:ℝ)⁻¹ • ((ContinuousLinearMap.proj 0 : Period →L[ℝ] ℝ).comp (capSymbol (fun _ => Y)))

theorem crossFunctional_apply (Y X : Two) : crossFunctional Y X = formPfCross X Y := by
  change (2:ℝ)⁻¹ * (2 * formPfCross X Y) = _
  ring

theorem cross_zero_right (X : Two) : formPfCross X 0 = 0 := by
  rw [cross_commute,←crossFunctional_apply,map_zero]

theorem translated_pair_derivative (h : ∀ x, LocallyExact U x) (k : ∀ x, LocallyExact V x)
    (cp : HasCompactSupport (bundled U)) (cq : HasCompactSupport (bundled V)) (v : C2) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ x, formPfCross (bundled U (x+t • v)) (bundled V x) ∂windowHaar)
      0 s := by
  have sm : ContDiff ℝ ∞ (bundled U) := contDiff_iff_contDiffAt.mpr fun x => (h x).smooth
  have cv : Continuous (bundled V) := continuous_iff_continuousAt.mpr fun x => (k x).smooth.continuousAt
  let f (t : ℝ) (x : C2) := formPfCross (bundled U (x+t • v)) (bundled V x)
  let g (z : ℝ × C2) := formPfCross (fderiv ℝ (bundled U) (z.2+z.1 • v) v) (bundled V z.2)
  have cf (t) : Continuous (f t) := cross_continuous.comp
    ((sm.continuous.comp (continuous_id.add continuous_const)).prodMk cv)
  have cg : Continuous g := cross_continuous.comp
    ((((sm.continuous_fderiv (by simp)).comp
      (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply
      continuous_const).prodMk (cv.comp continuous_snd))
  let S := tsupport (bundled V)
  have hk : IsCompact S := cq.isCompact
  obtain ⟨C,bd⟩ := ((isCompact_closedBall s 1).prod hk).exists_bound_of_continuousOn cg.continuousOn
  have ic : HasCompactSupport (f s) := by
    apply HasCompactSupport.intro hk
    intro x hx
    simp [f,image_eq_zero_of_notMem_tsupport hx,cross_zero_right]
  have it : Integrable (S.indicator (fun _ => C)) windowHaar :=
    (integrable_indicator_iff hk.measurableSet).mpr (continuous_const.continuousOn.integrableOn_compact hk)
  have der (x : C2) (t : ℝ) : HasDerivAt (fun t => f t x) (g (t,x)) t := by
    have e := ((sm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add x))
    have a := (crossFunctional (bundled V x)).hasFDerivAt.comp_hasDerivAt t e
    simpa only [Function.comp_def,id_eq,one_smul,crossFunctional_apply,f,g] using a
  have b (x : C2) (t : ℝ) (ht : t ∈ ball s 1) : ‖g (t,x)‖ ≤ S.indicator (fun _ => C) x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact bd (t,x) ⟨ball_subset_closedBall ht,hx⟩
    · rw [indicator_of_notMem hx]
      simp [g,image_eq_zero_of_notMem_tsupport hx,cross_zero_right]
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=windowHaar)
    (F:=f) (F':=fun t x => g (t,x)) (s:=ball s 1) (ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun t => (cf t).aestronglyMeasurable)
    ((cf s).integrable_of_hasCompactSupport ic)
    (cg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ b) it (ae_of_all _ fun x t _ => der x t)).2
  dsimp only [g] at d
  rw [translated_stokes h k cp] at d
  exact d

theorem compact_closed_pair_zero (h : ∀ x, LocallyExact U x) (k : ∀ x, LocallyExact V x)
    (cp : HasCompactSupport (bundled U)) (cq : HasCompactSupport (bundled V)) :
    (∫ x, formPfCross (bundled U x) (bundled V x) ∂windowHaar) = 0 := by
  have c := (cp.isCompact.prod cq.isCompact).image
    (continuous_fst.sub continuous_snd)
  obtain ⟨v,hv⟩ := (Set.ne_univ_iff_exists_notMem _).mp c.ne_univ
  have d := translated_pair_derivative h k cp cq v
  have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) 0 1
  simp only [zero_smul,add_zero,one_smul] at e
  rw [e]
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro x
  change formPfCross (bundled U (x+v)) (bundled V x) = 0
  by_cases hx : x ∈ tsupport (bundled V)
  · have a : x+v ∉ tsupport (bundled U) := fun ha =>
      hv ⟨(x+v,x),⟨ha,hx⟩,add_sub_cancel_left x v⟩
    rw [image_eq_zero_of_notMem_tsupport a,cross_commute,cross_zero_right]
  · rw [image_eq_zero_of_notMem_tsupport hx,cross_zero_right]

def constantPrimitive (Y : Two) : C2 →L[ℝ] Cot :=
  (2:ℝ)⁻¹ • LinearMap.toContinuousLinearMap {
    toFun := fun v => insertDir v Y
    map_add' := by
      intro v w
      apply ContinuousLinearMap.ext
      intro u
      simp only [_root_.add_apply,insertDir_apply,←twoEvaluation_apply,map_add,
        LinearMap.add_apply]
    map_smul' := by
      intro c v
      apply ContinuousLinearMap.ext
      intro u
      simp only [_root_.smul_apply,insertDir_apply,←twoEvaluation_apply,map_smul,
        LinearMap.smul_apply,RingHom.id_apply] }

theorem constantPrimitive_d (Y : Two) (x : C2) : dOne (constantPrimitive Y) x = Y := by
  ext w
  rw [show w = ![w 0,w 1] by funext i;fin_cases i <;> rfl,
    dOne_apply (constantPrimitive Y).differentiableAt,(constantPrimitive Y).hasFDerivAt.fderiv]
  change (2:ℝ)⁻¹ * insertDir (w 0) Y (w 1) - (2:ℝ)⁻¹ * insertDir (w 1) Y (w 0) = _
  rw [insertDir_apply,insertDir_apply,←twoEvaluation_apply,←twoEvaluation_apply,
    twoEvaluation_skew Y (w 1) (w 0)]
  ring

theorem compact_constant_pair (h : ∀ x, LocallyExact U x) (cp : HasCompactSupport (bundled U))
    (Y : Two) : Integrable (fun x => formPfCross Y (bundled U x)) windowHaar ∧
    (∫ x, formPfCross Y (bundled U x) ∂windowHaar) = 0 := by
  obtain ⟨χ,hs,hc,one⟩ := chart_cutoff_one cp.isCompact
  let a := fun x => χ x • constantPrimitive Y x
  have sm : ContDiff ℝ ∞ a := hs.smul (constantPrimitive Y).contDiff
  have c : HasCompactSupport a := hc.smul_right
  have e : (fun x => formPfCross Y (bundled U x)) =
      fun x => formPfCross (dOne a x) (bundled U x) := by
    funext x
    by_cases hx : x ∈ tsupport (bundled U)
    · have g : a =ᶠ[𝓝 x] ⇑(constantPrimitive Y) := by
        filter_upwards [one x hx] with y hy
        simp [a,hy]
      rw [(dOne_germ g).self_of_nhds,constantPrimitive_d]
    · rw [image_eq_zero_of_notMem_tsupport hx,cross_zero_right,cross_zero_right]
  rw [e]
  exact integral_closed_mixed windowHaar sm c h
theorem compact_pf_shift (h : ∀ x, LocallyExact U x) (cp : HasCompactSupport (bundled U))
    (Y : Two) : Integrable (fun x => formPf (Y + bundled U x) - formPf Y) windowHaar ∧
    (∫ x, formPf (Y + bundled U x) - formPf Y ∂windowHaar) = 0 := by
  have cv : Continuous (bundled U) := continuous_iff_continuousAt.mpr fun x => (h x).smooth.continuousAt
  have ic : HasCompactSupport (fun x => formPfCross (bundled U x) (bundled U x)) := by
    apply HasCompactSupport.intro cp.isCompact
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,cross_zero_right]
  have i : Integrable (fun x => formPfCross (bundled U x) (bundled U x)) windowHaar := (cross_continuous.comp (cv.prodMk cv)).integrable_of_hasCompactSupport ic
  obtain ⟨j,z⟩ := compact_constant_pair h cp Y
  have e : (fun x => formPf (Y + bundled U x) - formPf Y) =
      fun x => formPfCross Y (bundled U x) +
        (2:ℝ)⁻¹ * formPfCross (bundled U x) (bundled U x) := by
    funext x
    rw [cross_diagonal,formPfCross]
    ring
  rw [e]
  refine ⟨j.add (i.const_mul _),?_⟩
  rw [integral_add j (i.const_mul _),z,integral_const_mul,compact_closed_pair_zero h h cp cp]
  ring

end Ricci5.Kummer.Forms.IndependentMarking
