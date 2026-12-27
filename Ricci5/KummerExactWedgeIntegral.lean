import Ricci5.KummerMongePolarization
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Euclidean integration of mixed wedges of exact two-forms. The
compact support of just one primitive suffices. The directions are the
actual oriented real Kummer chart axes. -/
noncomputable section
open Function MeasureTheory
namespace Ricci5.Kummer.Forms
open CanonicalForm

private def derivAxis (i : Fin 4) (f : C2 → ℝ) (x : C2) := fderiv ℝ f x (oriented i)
private def coeff (a : One C2 ℝ) (i : Fin 4) (x : C2) := a x (oriented i)
private def curlEntry (a : One C2 ℝ) (i j : Fin 4) (x : C2) :=
  derivAxis i (coeff a j) x-derivAxis j (coeff a i) x

private theorem coeff_smooth {a : One C2 ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (coeff a i) := ha.clm_apply contDiff_const
private theorem deriv_smooth {f : C2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (derivAxis i f) := (hf.fderiv_right (by simp)).clm_apply contDiff_const
private theorem curl_smooth {a : One C2 ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (i j : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (curlEntry a i j) :=
  (deriv_smooth (coeff_smooth ha j) i).sub (deriv_smooth (coeff_smooth ha i) j)

private theorem coeff_eval {a : One C2 ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (x : C2) (i j : Fin 4) :
    dOne a x ![oriented i,oriented j]=curlEntry a i j x := by
  have diff := ha.differentiable (by simp) x
  have rule (k : Fin 4) : fderiv ℝ (coeff a k) x=
      ((ContinuousLinearMap.apply ℝ ℝ) (oriented k)).comp (fderiv ℝ a x) :=
    (((ContinuousLinearMap.apply ℝ ℝ) (oriented k)).hasFDerivAt.comp x diff.hasFDerivAt).fderiv
  rw [dOne_apply diff]
  simp only [curlEntry,derivAxis,rule,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]

private theorem commute_deriv {f : C2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : C2) (i j : Fin 4) :
    derivAxis i (derivAxis j f) x=derivAxis j (derivAxis i f) x := by
  have diff := (hf.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).differentiable (by norm_num) x
  have rule (k : Fin 4) : fderiv ℝ (derivAxis k f) x=
      ((ContinuousLinearMap.apply ℝ ℝ) (oriented k)).comp (fderiv ℝ (fderiv ℝ f) x) :=
    (((ContinuousLinearMap.apply ℝ ℝ) (oriented k)).hasFDerivAt.comp x diff.hasFDerivAt).fderiv
  simp only [derivAxis,rule,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply] at *
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem closed_entries {b : One C2 ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (x : C2) (i j k : Fin 4) :
    derivAxis i (curlEntry b j k) x-derivAxis j (curlEntry b i k) x+derivAxis k (curlEntry b i j) x=0 := by
  have d (l n : Fin 4) := (deriv_smooth (coeff_smooth hb l) n).differentiable (by simp) x
  have rule (l m n : Fin 4) : derivAxis l (curlEntry b m n) x=
      derivAxis l (derivAxis m (coeff b n)) x-derivAxis l (derivAxis n (coeff b m)) x :=
    congrArg (fun T : C2 →L[ℝ] ℝ => T (oriented l)) ((d n m).hasFDerivAt.sub (d m n).hasFDerivAt).fderiv
  rw [rule,rule,rule]
  linear_combination (commute_deriv (coeff_smooth hb k) x i j) -
    (commute_deriv (coeff_smooth hb j) x i k)+(commute_deriv (coeff_smooth hb i) x j k)

private def wedgeThree (a b : One C2 ℝ) (i j k : Fin 4) (x : C2) :=
  coeff a i x*curlEntry b j k x-coeff a j x*curlEntry b i k x+coeff a k x*curlEntry b i j x

private theorem three_smooth {a b : One C2 ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (i j k : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (wedgeThree a b i j k) :=
  (((coeff_smooth ha i).mul (curl_smooth hb j k)).sub ((coeff_smooth ha j).mul (curl_smooth hb i k))).add
    ((coeff_smooth ha k).mul (curl_smooth hb i j))

private theorem three_derivative {a b : One C2 ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (l i j k : Fin 4) (x : C2) :
    derivAxis l (wedgeThree a b i j k) x =
      derivAxis l (coeff a i) x*curlEntry b j k x+coeff a i x*derivAxis l (curlEntry b j k) x-
      (derivAxis l (coeff a j) x*curlEntry b i k x+coeff a j x*derivAxis l (curlEntry b i k) x)+
      (derivAxis l (coeff a k) x*curlEntry b i j x+coeff a k x*derivAxis l (curlEntry b i j) x) := by
  have u (m : Fin 4) := ((coeff_smooth ha m).differentiable (by simp) x).hasFDerivAt
  have v (m n : Fin 4) := ((curl_smooth hb m n).differentiable (by simp) x).hasFDerivAt
  have rule := ((((u i).mul (v j k)).sub ((u j).mul (v i k))).add ((u k).mul (v i j))).fderiv
  rw [derivAxis,show fderiv ℝ (wedgeThree a b i j k) x=_ from rule]
  simp only [derivAxis,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem mixed_wedge_divergence {a b : One C2 ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (x : C2) : formPfCross (dOne a x) (dOne b x)=
      derivAxis 0 (wedgeThree a b 1 2 3) x-derivAxis 1 (wedgeThree a b 0 2 3) x+
      derivAxis 2 (wedgeThree a b 0 1 3) x-derivAxis 3 (wedgeThree a b 0 1 2) x := by
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,coeff_eval ha,coeff_eval hb,
    three_derivative ha hb]
  have expand (i j : Fin 4) : curlEntry a i j x=derivAxis i (coeff a j) x-derivAxis j (coeff a i) x := rfl
  simp only [expand]
  linear_combination coeff a 0 x*(closed_entries hb x 1 2 3)-coeff a 1 x*(closed_entries hb x 0 2 3)+
    coeff a 2 x*(closed_entries hb x 0 1 3)-coeff a 3 x*(closed_entries hb x 0 1 2)

theorem integral_exact_mixed (μ : Measure C2) [μ.IsAddHaarMeasure]
    {a b : One C2 ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (ca : HasCompactSupport a) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    (∫ x, formPfCross (dOne a x) (dOne b x) ∂μ)=0 := by
  have support (i j k : Fin 4) : HasCompactSupport (wedgeThree a b i j k) :=
    ca.mono fun x hx hzero => hx (by simp [wedgeThree,coeff,hzero])
  have inte (l i j k : Fin 4) : Integrable (derivAxis l (wedgeThree a b i j k)) μ :=
    (deriv_smooth (three_smooth ha hb i j k) l).continuous.integrable_of_hasCompactSupport
      ((support i j k).fderiv_apply ℝ _)
  have vanish (l i j k : Fin 4) : (∫ x, derivAxis l (wedgeThree a b i j k) x ∂μ)=0 := by
    let g := wedgeThree a b i j k
    have sm := three_smooth ha hb i j k
    have iv : Integrable (fun x => fderiv ℝ g x (oriented l)) μ := inte l i j k
    have eqn := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=μ) (f:=fun _ => (1:ℝ)) (g:=g)
      (v:=oriented l) (by simp) (by simpa only [one_mul] using iv)
      (by simpa [g] using sm.continuous.integrable_of_hasCompactSupport (support i j k))
      (fun x _ => differentiableAt_const _) (fun x _ => sm.differentiable (by simp) x)
    simpa [derivAxis,g] using eqn
  simp_rw [mixed_wedge_divergence ha hb]
  have ab : Integrable (fun x => derivAxis 0 (wedgeThree a b 1 2 3) x-derivAxis 1 (wedgeThree a b 0 2 3) x) μ :=
    (inte 0 1 2 3).sub (inte 1 0 2 3)
  have abc : Integrable (fun x => derivAxis 0 (wedgeThree a b 1 2 3) x-derivAxis 1 (wedgeThree a b 0 2 3) x+
      derivAxis 2 (wedgeThree a b 0 1 3) x) μ := ab.add (inte 2 0 1 3)
  rw [integral_sub abc (inte 3 0 1 2),integral_add ab (inte 2 0 1 3),
    integral_sub (inte 0 1 2 3) (inte 1 0 2 3)]
  simp only [vanish]; ring

end Ricci5.Kummer.Forms
