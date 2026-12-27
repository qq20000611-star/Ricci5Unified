import Ricci5.KummerChartInterior
import Mathlib.Analysis.Fourier.FourierTransformDeriv

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Test compactly supported weak derivatives against Fourier characters. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open scoped FourierTransform RealInnerProductSpace
open Real

theorem chart_cutoff_one {S : Set C2} (h : IsCompact S) :
    ∃ χ : C2 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ x ∈ S, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨r,hr⟩ := h.isBounded.subset_ball 0
  obtain ⟨χ,sm,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n:=(⊤ : ℕ∞))
    (show IsOpen (Metric.ball (0:C2) (r+1)) from Metric.isOpen_ball)
    (show IsClosed (Metric.closedBall (0:C2) r) from Metric.isClosed_closedBall)
    (Metric.closedBall_subset_ball (by linarith))
  refine ⟨χ,sm,?_,?_⟩
  · apply (isCompact_closedBall (0:C2) (r+1)).of_isClosed_subset (isClosed_tsupport _)
    unfold tsupport
    rw [supp]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  intro x hx
  filter_upwards [Metric.isOpen_ball.mem_nhds (hr hx)] with y hy
  exact (one y).mp (Metric.ball_subset_closedBall hy)

theorem ChartWeakDerivative.complex_test {f g : C2 → ℝ} {v : C2}
    (h : ChartWeakDerivative f v g) (hf : MemLp f 2 windowHaar)
    {φ : C2 → ℂ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, f x • fderiv ℝ φ x v ∂windowHaar) = -(∫ x, g x • φ x ∂windowHaar) := by
  have mp : MemLp φ 2 windowHaar := hs.continuous.memLp_of_hasCompactSupport hc
  have md : MemLp (fun x => fderiv ℝ φ x v) 2 windowHaar :=
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have i₁ : Integrable (fun x => f x • fderiv ℝ φ x v) windowHaar := by
    simp only [Complex.real_smul]
    exact hf.ofReal.integrable_mul md
  have i₂ : Integrable (fun x => g x • φ x) windowHaar := by
    simp only [Complex.real_smul]
    exact h.1.ofReal.integrable_mul mp
  have proj (L : ℂ →L[ℝ] ℝ) : L (∫ x, f x • fderiv ℝ φ x v ∂windowHaar) =
      L (-(∫ x, g x • φ x ∂windowHaar)) := by
    have rule (x) : fderiv ℝ (L ∘ φ) x = L.comp (fderiv ℝ φ x) := by
      rw [fderiv_comp x L.differentiableAt (hs.differentiable (by simp) x),L.fderiv]
    have e := h.2 (L ∘ φ) (L.contDiff.comp hs) (hc.comp_left (map_zero L))
    rw [map_neg,←L.integral_comp_comm i₁,←L.integral_comp_comm i₂]
    simpa only [rule,ContinuousLinearMap.comp_apply,Function.comp_apply,map_smul,smul_eq_mul] using e
  exact Complex.ext (proj Complex.reCLM) (proj Complex.imCLM)

def chartLift (f : C2 → ℝ) (y : Space) : ℂ := (f (waveWindow y) : ℂ)
def chartChar (ξ : Space) (x : C2) : ℂ := 𝐞 (-⟪waveWindow.symm x,ξ⟫)

theorem chartLift_integrable {f : C2 → ℝ} (hf : MemLp f 2 windowHaar)
    (hc : HasCompactSupport f) : Integrable (chartLift f) := by
  have i : Integrable f windowHaar :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
      ((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact hc.isCompact)
  exact waveWindow_measure.integrable_comp_of_integrable i.ofReal

theorem chartLift_fourier (f : C2 → ℝ) (ξ : Space) :
    𝓕 (chartLift f) ξ = ∫ x, f x • chartChar ξ x ∂windowHaar := by
  rw [←waveWindow_measure.integral_comp waveWindow.toHomeomorph.measurableEmbedding,
    Real.fourier_eq]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [chartLift,chartChar,ContinuousLinearEquiv.symm_apply_apply,Circle.smul_def,
    Complex.real_smul,smul_eq_mul,mul_comm]

theorem chartChar_smooth (ξ : Space) : ContDiff ℝ ∞ (chartChar ξ) := by
  unfold chartChar
  simp only [Real.fourierChar_apply]
  have e : ContDiff ℝ ∞ (fun x => 2 * π * -⟪waveWindow.symm x,ξ⟫) :=
    contDiff_const.mul ((((innerSL ℝ).flip ξ).contDiff.comp waveWindow.symm.contDiff).neg)
  exact ((Complex.ofRealCLM.contDiff.comp e).mul contDiff_const).cexp

theorem chartChar_dir (ξ : Space) (x v : C2) :
    fderiv ℝ (chartChar ξ) x v =
      (-2 * π * Complex.I * (⟪waveWindow.symm v,ξ⟫ : ℂ)) * chartChar ξ x := by
  let F : Space → ℂ := fun y => 𝐞 (-⟪y,ξ⟫)
  have d : Differentiable ℝ F := Real.differentiable_fourierChar_neg_bilinear_left
    (innerSL ℝ) ξ
  change fderiv ℝ (F ∘ waveWindow.symm) x v = _
  rw [fderiv_comp x (d _) waveWindow.symm.differentiableAt,waveWindow.symm.fderiv,
    ContinuousLinearMap.comp_apply]
  exact Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ)
    (waveWindow.symm x) (waveWindow.symm v) ξ

theorem ChartWeakDerivative.fourier {f g : C2 → ℝ} {v : C2}
    (h : ChartWeakDerivative f v g) (hf : MemLp f 2 windowHaar)
    (cf : HasCompactSupport f) (cg : HasCompactSupport g) (ξ : Space) :
    𝓕 (chartLift g) ξ =
      (2 * π * Complex.I * (⟪waveWindow.symm v,ξ⟫ : ℂ)) * 𝓕 (chartLift f) ξ := by
  obtain ⟨χ,hs,hc,one⟩ := chart_cutoff_one (cf.isCompact.union cg.isCompact)
  let φ : C2 → ℂ := fun x => χ x • chartChar ξ x
  have sm : ContDiff ℝ ∞ φ := hs.smul (chartChar_smooth ξ)
  have cp : HasCompactSupport φ := hc.smul_right
  let z : ℂ := 2 * π * Complex.I * (⟪waveWindow.symm v,ξ⟫ : ℂ)
  have e := h.complex_test hf sm cp
  have l : (fun x => f x • fderiv ℝ φ x v) = fun x => -z * (f x • chartChar ξ x) := by
    funext x
    by_cases hx : x ∈ tsupport f
    · have eq : φ =ᶠ[𝓝 x] chartChar ξ := by
        filter_upwards [one x (Or.inl hx)] with y hy
        simp [φ,hy]
      rw [eq.fderiv_eq,chartChar_dir]
      simp only [z,Complex.real_smul]
      ring
    simp [image_eq_zero_of_notMem_tsupport hx]
  have r : (fun x => g x • φ x) = fun x => g x • chartChar ξ x := by
    funext x
    by_cases hx : x ∈ tsupport g
    · simp [φ,(one x (Or.inr hx)).self_of_nhds]
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [l,r,integral_const_mul,neg_mul,neg_inj] at e
  rw [chartLift_fourier,chartLift_fourier]
  exact e.symm

end Ricci5.Kummer.Forms.IndependentMarking
