import Ricci5.KummerFirstOrderPairing

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Distributional derivative bounds directly for the original L² fields. -/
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

open scoped RealInnerProductSpace

theorem chart_inner_integral {f g : C2 → ℝ} (hf : MemLp f 2 windowHaar)
    (hg : MemLp g 2 windowHaar) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂windowHaar := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

theorem chartNorm_sq {f : C2 → ℝ} (hf : MemLp f 2 windowHaar) :
    ‖hf.toLp f‖^2 = ∫ x, f x ^ 2 ∂windowHaar := by
  rw [←real_inner_self_eq_norm_sq,chart_inner_integral]
  simp only [sq]

theorem chartDir_L2 {f : C2 → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (v : C2) :
    MemLp (fun x => fderiv ℝ f x v) 2 windowHaar :=
  ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ v)

theorem LocalJetTest.distribution_bound {u : ChartVector} {V : Set C2} (h : LocalJetTest u V)
    (d : JetIndex) {φ : C2 → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, u d.2 x * fderiv ℝ φ x (tangentBasis d.1) ∂windowHaar)^2 ≤
      (∫ x, realEnergy (firstJetAt u x) ∂windowHaar) * ∫ x, φ x ^ 2 ∂windowHaar := by
  have mp : MemLp φ 2 windowHaar := hs.continuous.memLp_of_hasCompactSupport hc
  have mu : MemLp (u d.2) 2 windowHaar :=
    (h.smooth d.2).continuous.memLp_of_hasCompactSupport (h.compact d.2)
  have du := chartDir_L2 (h.smooth d.2) (h.compact d.2) (tangentBasis d.1)
  have dp := chartDir_L2 hs hc (tangentBasis d.1)
  have ip := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f:=u d.2)
    (g:=φ) (v:=tangentBasis d.1) (du.integrable_mul mp) (mu.integrable_mul dp)
    (mu.integrable_mul mp) (fun x _ => (h.smooth d.2).differentiable (by simp) x)
    (fun x _ => hs.differentiable (by simp) x)
  rw [ip,neg_sq,←chart_inner_integral du mp,←sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans
  rw [mul_pow,chartNorm_sq du,chartNorm_sq mp]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  have iu : Integrable (fun x => (firstJetAt u x d)^2) windowHaar := by
    simp only [sq]
    exact du.integrable_mul du
  apply integral_mono iu h.gradient_integrable
  intro x
  exact Finset.single_le_sum (f:=fun i => (firstJetAt u x i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ d)

theorem CompactMatrixSystem.distribution_bound {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (d : JetIndex) (φ : C2 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, w d.2 x * fderiv ℝ φ x (tangentBasis d.1) ∂windowHaar)^2 ≤
        L * ∫ x, φ x ^ 2 ∂windowHaar := by
  obtain ⟨κ,hk⟩ := chartKernel_exists
  obtain ⟨L,hl,bd⟩ := h.dilated_energy hk
  refine ⟨L,hl,?_⟩
  intro d φ hs hc
  have iw : Integrable (w d.2) windowHaar :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
      (((h.unknown d.2).1.locallyIntegrable (by norm_num)).integrableOn_isCompact
        (h.unknown d.2).2.1.isCompact)
  have lim := chart_pair_tendsto iw hk
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ (tangentBasis d.1))
  apply le_of_tendsto (lim.pow 2)
  filter_upwards [h.dilated_test hk,bd] with t test energy
  exact (test.distribution_bound d hs hc).trans
    (mul_le_mul_of_nonneg_right energy (integral_nonneg fun _ => sq_nonneg _))

end Ricci5.Kummer.Forms.IndependentMarking
