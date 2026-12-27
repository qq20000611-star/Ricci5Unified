import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitExceptionalFibreEndpoint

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

open private derivAxis coeff coeff_eval curlEntry curl_smooth closed_entries wedgeThree
  from Ricci5.KummerExactWedgeIntegral
private theorem coeff_smooth_one {a : One C2 ℝ} (ha : ContDiff ℝ 1 a) (i : Fin 4) :
    ContDiff ℝ 1 (coeff a i) := ha.clm_apply contDiff_const
private theorem coeff_eval_one {a : One C2 ℝ} (ha : ContDiff ℝ 1 a) (x : C2) (i j : Fin 4) :
    dOne a x ![oriented i,oriented j]=curlEntry a i j x := by
  have diff := ha.differentiable (by simp) x
  have rule (k : Fin 4) : fderiv ℝ (coeff a k) x=
      ((ContinuousLinearMap.apply ℝ ℝ) (oriented k)).comp (fderiv ℝ a x) :=
    (((ContinuousLinearMap.apply ℝ ℝ) (oriented k)).hasFDerivAt.comp x diff.hasFDerivAt).fderiv
  rw [dOne_apply diff]
  simp only [curlEntry,derivAxis,rule,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]

private theorem three_smooth_one {a b : One C2 ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (i j k : Fin 4) : ContDiff ℝ 1 (wedgeThree a b i j k) :=
  (((coeff_smooth_one ha i).mul ((curl_smooth hb j k).of_le (by simp))).sub ((coeff_smooth_one ha j).mul ((curl_smooth hb i k).of_le (by simp)))).add
    ((coeff_smooth_one ha k).mul ((curl_smooth hb i j).of_le (by simp)))

private theorem three_derivative_one {a b : One C2 ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (l i j k : Fin 4) (x : C2) :
    derivAxis l (wedgeThree a b i j k) x =
      derivAxis l (coeff a i) x*curlEntry b j k x+coeff a i x*derivAxis l (curlEntry b j k) x-
      (derivAxis l (coeff a j) x*curlEntry b i k x+coeff a j x*derivAxis l (curlEntry b i k) x)+
      (derivAxis l (coeff a k) x*curlEntry b i j x+coeff a k x*derivAxis l (curlEntry b i j) x) := by
  have u (m : Fin 4) := ((coeff_smooth_one ha m).differentiable (by simp) x).hasFDerivAt
  have v (m n : Fin 4) := ((curl_smooth hb m n).differentiable (by simp) x).hasFDerivAt
  have rule := ((((u i).mul (v j k)).sub ((u j).mul (v i k))).add ((u k).mul (v i j))).fderiv
  rw [derivAxis,show fderiv ℝ (wedgeThree a b i j k) x=_ from rule]
  simp only [derivAxis,_root_.add_apply,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem mixed_wedge_divergence_one {a b : One C2 ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (x : C2) : formPfCross (dOne a x) (dOne b x)=
      derivAxis 0 (wedgeThree a b 1 2 3) x-derivAxis 1 (wedgeThree a b 0 2 3) x+
      derivAxis 2 (wedgeThree a b 0 1 3) x-derivAxis 3 (wedgeThree a b 0 1 2) x := by
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,coeff_eval_one ha,coeff_eval hb,
    three_derivative_one ha hb]
  have expand (i j : Fin 4) : curlEntry a i j x=derivAxis i (coeff a j) x-derivAxis j (coeff a i) x := rfl
  simp only [expand]
  linear_combination coeff a 0 x*(closed_entries hb x 1 2 3)-coeff a 1 x*(closed_entries hb x 0 2 3)+
    coeff a 2 x*(closed_entries hb x 0 1 3)-coeff a 3 x*(closed_entries hb x 0 1 2)

theorem closed_divergence_one {B : PairField C2} (h : ∀ x, LocallyExact B x) {a : One C2 ℝ}
    (ha : ContDiff ℝ 1 a) (x : C2) :
    formPfCross (dOne a x) (bundled B x) =
      derivAxis 0 (mixedFlux a B 1 2 3) x - derivAxis 1 (mixedFlux a B 0 2 3) x +
      derivAxis 2 (mixedFlux a B 0 1 3) x - derivAxis 3 (mixedFlux a B 0 1 2) x := by
  obtain ⟨b,hb,e⟩ := smooth_local_primitive (h x)
  have g (l i j k : Fin 4) : derivAxis l (mixedFlux a B i j k) x =
      derivAxis l (wedgeThree a b i j k) x :=
    congrArg (fun T : C2 →L[ℝ] ℝ => T (oriented l)) (mixedFlux_germ hb e a i j k).fderiv_eq
  rw [e.eq_of_nhds,g,g,g,g]
  exact mixed_wedge_divergence_one ha hb x


theorem integral_closed_mixed_one (μ : Measure C2) [μ.IsAddHaarMeasure]
    {a : One C2 ℝ} {B : PairField C2} (ha : ContDiff ℝ 1 a) (ca : HasCompactSupport a)
    (h : ∀ x, LocallyExact B x) :
    Integrable (fun x => formPfCross (dOne a x) (bundled B x)) μ ∧
    (∫ x, formPfCross (dOne a x) (bundled B x) ∂μ)=0 := by
  have smoothFlux (i j k : Fin 4) : ContDiff ℝ 1 (mixedFlux a B i j k) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨b,hb,e⟩ := smooth_local_primitive (h x)
    exact (three_smooth_one ha hb i j k).contDiffAt.congr_of_eventuallyEq (mixedFlux_germ hb e a i j k)
  have support (i j k : Fin 4) : HasCompactSupport (mixedFlux a B i j k) :=
    ca.mono fun x hx hzero => hx (by simp [mixedFlux,coeff,hzero])
  have inte (l i j k : Fin 4) : Integrable (derivAxis l (mixedFlux a B i j k)) μ :=
    (((smoothFlux i j k).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((support i j k).fderiv_apply ℝ _)
  have vanish (l i j k : Fin 4) : (∫ x, derivAxis l (mixedFlux a B i j k) x ∂μ)=0 := by
    let g := mixedFlux a B i j k
    have sm := smoothFlux i j k
    have iv : Integrable (fun x => fderiv ℝ g x (oriented l)) μ := inte l i j k
    have eqn := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=μ) (f:=fun _ => (1:ℝ)) (g:=g)
      (v:=oriented l) (by simp) (by simpa only [one_mul] using iv)
      (by simpa [g] using sm.continuous.integrable_of_hasCompactSupport (support i j k))
      (fun x _ => differentiableAt_const _) (fun x _ => sm.differentiable (by simp) x)
    simpa [derivAxis,g] using eqn
  simp_rw [closed_divergence_one h ha]
  have ab : Integrable (fun x => derivAxis 0 (mixedFlux a B 1 2 3) x-derivAxis 1 (mixedFlux a B 0 2 3) x) μ :=
    (inte 0 1 2 3).sub (inte 1 0 2 3)
  have abc : Integrable (fun x => derivAxis 0 (mixedFlux a B 1 2 3) x-derivAxis 1 (mixedFlux a B 0 2 3) x+
      derivAxis 2 (mixedFlux a B 0 1 3) x) μ := ab.add (inte 2 0 1 3)
  refine ⟨abc.sub (inte 3 0 1 2),?_⟩
  rw [integral_sub abc (inte 3 0 1 2),integral_add ab (inte 2 0 1 3),
    integral_sub (inte 0 1 2 3) (inte 1 0 2 3)]
  simp only [vanish]; ring


theorem exceptional_compact_stokes (M : IndependentMarking) (b : Tip) (i : ChartIndex)
    {a : One C2 ℝ} (ha : ContDiff ℝ 1 a) (ca : HasCompactSupport a) :
    Integrable (fun x => formPfCross (dOne a x) (M.exceptionalSeed b i x)) windowHaar ∧
    (∫ x, formPfCross (dOne a x) (M.exceptionalSeed b i x) ∂windowHaar) = 0 := by
  let f (s : Bool) := fun x => formPfCross (dOne a x)
    ((M.changeTip b s).markedTest (component 0) i x)
  have p (s : Bool) : Integrable (f s) windowHaar ∧ (∫ x, f s x ∂windowHaar) = 0 :=
    integral_closed_mixed_one windowHaar ha ca
      (((M.changeTip b s).tip (index i)).field_exact (component 0) i)
  have e : (fun x => formPfCross (dOne a x) (M.exceptionalSeed b i x)) =
      fun x => M.boltFactor b * (f false x - f true x) := by
    funext x
    simp only [exceptionalSeed,Pi.smul_apply,Pi.sub_apply,f]
    rw [cross_commute,←crossFunctional_apply,map_smul,map_sub,smul_eq_mul,
      crossFunctional_apply,crossFunctional_apply,cross_commute,cross_commute _ (dOne a x)]
  rw [e]
  refine ⟨((p false).1.sub (p true).1).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub (p false).1 (p true).1,(p false).2,(p true).2,sub_zero,mul_zero]

theorem exceptional_chart_stokes (M : IndependentMarking) (b : Tip) (s : Bool)
    {a : One C2 ℝ} (ha : ∀ x : C2, radiusSq x < coreRadius^2 → ContDiffAt ℝ 1 a x)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f) :
    let u := fun x : C2 => f x.1 • a x
    Integrable (fun x => formPfCross (dOne u x) (M.exceptionalSeed b (.cap b s) x)) windowHaar ∧
    (∫ x, formPfCross (dOne u x) (M.exceptionalSeed b (.cap b s) x) ∂windowHaar) = 0 := by
  intro u
  let R := coreRadius^2/2
  have lo : 2*(M.tip b).scale.S < R := (M.tip b).scale.fit.trans (by unfold R; core_bound)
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
  have eq : (fun x => formPfCross (dOne u x) (M.exceptionalSeed b (.cap b s) x)) =
      fun x => formPfCross (dOne v x) (M.exceptionalSeed b (.cap b s) x) := by
    funext x
    by_cases hx : 2*(M.tip b).scale.S < radiusSq x
    · rw [M.exceptional_exterior b s hx,cross_zero_right,cross_zero_right]
    have e : v =ᶠ[𝓝 x] u := by
      filter_upwards [radiusSq_continuous.continuousAt.eventually
        (gt_mem_nhds ((le_of_not_gt hx).trans_lt lo))] with y hy
      rw [show v y = χ y • u y from rfl,(one y).mp (le_of_lt hy),one_smul]
    rw [(dOne_germ e).self_of_nhds]
  rw [eq]
  exact M.exceptional_compact_stokes b _ sv cv

end Ricci5.Kummer.Forms.IndependentMarking
