import Ricci5.KummerOrbitCollarBound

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


open QuatCalc
open private coeff curlEntry derivAxis from Ricci5.KummerExactWedgeIntegral
open private coeff_eval_one coeff_smooth_one from Ricci5.KummerOrbitExceptionalFibreStokes

private def capEntry (B : C2 → Two) (j k : Fin 4) (x : C2) :=
  B x ![oriented j,oriented k]

private def capFluxThree (a : One C2 ℝ) (B : C2 → Two) (i j k : Fin 4) (x : C2) :=
  coeff a i x * capEntry B j k x - coeff a j x * capEntry B i k x + coeff a k x * capEntry B i j x

private theorem entrySmooth {B : C2 → Two} (h : ContDiff ℝ ∞ B) (i j : Fin 4) :
    ContDiff ℝ 1 (capEntry B i j) :=
  (ContinuousAlternatingMap.apply ℝ C2 ℝ ![oriented i,oriented j]).contDiff.comp (h.of_le (by simp))

private theorem cap_flux_smooth {a : One C2 ℝ} {b : C2 → Two} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ ∞ b)
    (i j k : Fin 4) : ContDiff ℝ 1 (capFluxThree a b i j k) :=
  (((coeff_smooth_one ha i).mul ((entrySmooth hb j k).of_le (by simp))).sub ((coeff_smooth_one ha j).mul ((entrySmooth hb i k).of_le (by simp)))).add
    ((coeff_smooth_one ha k).mul ((entrySmooth hb i j).of_le (by simp)))

private theorem cap_flux_deriv {a : One C2 ℝ} {b : C2 → Two} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ ∞ b)
    (l i j k : Fin 4) (x : C2) :
    derivAxis l (capFluxThree a b i j k) x =
      derivAxis l (coeff a i) x*capEntry b j k x+coeff a i x*derivAxis l (capEntry b j k) x-
      (derivAxis l (coeff a j) x*capEntry b i k x+coeff a j x*derivAxis l (capEntry b i k) x)+
      (derivAxis l (coeff a k) x*capEntry b i j x+coeff a k x*derivAxis l (capEntry b i j) x) := by
  have u (m : Fin 4) := ((coeff_smooth_one ha m).differentiable (by simp) x).hasFDerivAt
  have v (m n : Fin 4) := ((entrySmooth hb m n).differentiable (by simp) x).hasFDerivAt
  have rule := ((((u i).mul (v j k)).sub ((u j).mul (v i k))).add ((u k).mul (v i j))).fderiv
  rw [derivAxis,show fderiv ℝ (capFluxThree a b i j k) x=_ from rule]
  simp only [derivAxis,_root_.add_apply,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem cap_flux_divergence {a : One C2 ℝ} {b : C2 → Two} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ ∞ b)
    (cl : extDeriv b = 0) (x : C2) : formPfCross (dOne a x) (b x)=
      derivAxis 0 (capFluxThree a b 1 2 3) x-derivAxis 1 (capFluxThree a b 0 2 3) x+
      derivAxis 2 (capFluxThree a b 0 1 3) x-derivAxis 3 (capFluxThree a b 0 1 2) x := by
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,coeff_eval_one ha,
    cap_flux_deriv ha hb]
  have expand (i j : Fin 4) : curlEntry a i j x=derivAxis i (coeff a j) x-derivAxis j (coeff a i) x := rfl
  simp only [expand,capEntry]
  have closed_entries (_ : ContDiff ℝ ∞ b) (z : C2) (i j k : Fin 4) :
      derivAxis i (capEntry b j k) z - derivAxis j (capEntry b i k) z +
        derivAxis k (capEntry b i j) z = 0 :=
    cyclic (hb.differentiable (by simp) z) (congrFun cl z) (oriented i) (oriented j) (oriented k)
  linear_combination coeff a 0 x*(closed_entries hb x 1 2 3)-coeff a 1 x*(closed_entries hb x 0 2 3)+
    coeff a 2 x*(closed_entries hb x 0 1 3)-coeff a 3 x*(closed_entries hb x 0 1 2)

theorem compact_cap_stokes (μ : Measure C2) [μ.IsAddHaarMeasure]
    {a : One C2 ℝ} {B : C2 → Two} (ha : ContDiff ℝ 1 a) (ca : HasCompactSupport a)
    (h : ContDiff ℝ ∞ B) (cl : extDeriv B = 0) :
    Integrable (fun x => formPfCross (dOne a x) (B x)) μ ∧
    (∫ x, formPfCross (dOne a x) (B x) ∂μ)=0 := by
  have smoothFlux (i j k : Fin 4) : ContDiff ℝ 1 (capFluxThree a B i j k) := by
    exact cap_flux_smooth ha h i j k
  have support (i j k : Fin 4) : HasCompactSupport (capFluxThree a B i j k) :=
    ca.mono fun x hx hzero => hx (by simp [capFluxThree,coeff,hzero])
  have inte (l i j k : Fin 4) : Integrable (derivAxis l (capFluxThree a B i j k)) μ :=
    (((smoothFlux i j k).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((support i j k).fderiv_apply ℝ _)
  have vanish (l i j k : Fin 4) : (∫ x, derivAxis l (capFluxThree a B i j k) x ∂μ)=0 := by
    let g := capFluxThree a B i j k
    have sm := smoothFlux i j k
    have iv : Integrable (fun x => fderiv ℝ g x (oriented l)) μ := inte l i j k
    have eqn := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=μ) (f:=fun _ => (1:ℝ)) (g:=g)
      (v:=oriented l) (by simp) (by simpa only [one_mul] using iv)
      (by simpa [g] using sm.continuous.integrable_of_hasCompactSupport (support i j k))
      (fun x _ => differentiableAt_const _) (fun x _ => sm.differentiable (by simp) x)
    simpa [derivAxis,g] using eqn
  simp_rw [cap_flux_divergence ha h cl]
  have ab : Integrable (fun x => derivAxis 0 (capFluxThree a B 1 2 3) x-derivAxis 1 (capFluxThree a B 0 2 3) x) μ :=
    (inte 0 1 2 3).sub (inte 1 0 2 3)
  have abc : Integrable (fun x => derivAxis 0 (capFluxThree a B 1 2 3) x-derivAxis 1 (capFluxThree a B 0 2 3) x+
      derivAxis 2 (capFluxThree a B 0 1 3) x) μ := ab.add (inte 2 0 1 3)
  refine ⟨abc.sub (inte 3 0 1 2),?_⟩
  rw [integral_sub abc (inte 3 0 1 2),integral_add ab (inte 2 0 1 3),
    integral_sub (inte 0 1 2 3) (inte 1 0 2 3)]
  simp only [vanish]; ring



end Ricci5.Kummer.Forms.IndependentMarking
