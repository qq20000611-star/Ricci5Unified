import Ricci5.KummerOrbitExceptionalMollify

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

variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}

variable {w : C2 → Two} {κ : C2 → ℝ} {S : Set C2} {P : C2 → WedgeRows} {D : ℝ}

theorem smoothTwo_bound (hw : Integrable w windowHaar) (hs : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (x : C2) :
    ‖smoothTwo w κ x‖ ≤ chartMollify (fun y => ‖w y‖) (jetKernelCost κ) x := by
  obtain ⟨ct,cp,_⟩ := jetKernelCost_properties hs hc
  have it := chartMollify_int hw.norm.locallyIntegrable ct cp x
  change ‖∫ y, κ (x-y) • w y ∂windowHaar‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (smoothTwo_int hw.locallyIntegrable hs.continuous hc x).norm it
  intro y
  dsimp only
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)

theorem smoothTwo_symbol (hw : Integrable w windowHaar) (hs : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (dp : 0 ≤ D)
    (lip : ∀ x ∈ S, ∀ y ∈ S, ‖P x - P y‖ ≤ D*‖x-y‖)
    (off : ∀ y ∉ S, w y = 0) (ker : ∀ y ∈ S, P y (w y) = 0)
    {x v : C2} (hx : x ∈ S) (hv : ‖v‖ ≤ 1) :
    ‖P x (fderiv ℝ (smoothTwo w κ) x v)‖ ≤
      D * chartMollify (fun y => ‖w y‖) (jetKernelCost κ) x := by
  obtain ⟨ct,cp,_⟩ := jetKernelCost_properties hs hc
  have it := chartMollify_int hw.norm.locallyIntegrable ct cp x
  have cd : Continuous (jetKernelDir κ v) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have i := smoothTwo_int hw.locallyIntegrable cd (hc.fderiv_apply ℝ v) x
  rw [smoothTwo_derivative hw hs hc]
  change ‖P x (∫ y, jetKernelDir κ v (x-y) • w y ∂windowHaar)‖ ≤ _
  rw [←(P x).integral_comp_comm i,chartMollify_eval,←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono ((P x).integrable_comp i).norm (it.const_mul D)
  intro y
  by_cases hy : y ∈ S
  · have dd : ‖jetKernelDir κ v (x-y)‖ ≤ ‖fderiv ℝ κ (x-y)‖ :=
      ((fderiv ℝ κ (x-y)).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
    have pw : ‖P x (w y)‖ ≤ D*‖x-y‖*‖w y‖ := by
      have z := (P x - P y).le_opNorm (w y)
      rw [_root_.sub_apply,ker y hy,sub_zero] at z
      exact z.trans (mul_le_mul_of_nonneg_right (lip x hx y hy) (norm_nonneg _))
    dsimp only
    rw [map_smul,norm_smul]
    apply (mul_le_mul dd pw (norm_nonneg _) (norm_nonneg _)).trans
    unfold jetKernelCost
    linarith only [mul_nonneg dp (mul_nonneg (norm_nonneg (w y)) (abs_nonneg (κ (x-y))))]
  · simp [off y hy]

theorem compact_derivative_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : C2 → E} (hk : IsCompact S) (cv : Convex ℝ S) (df : ∀ x ∈ S, ContDiffAt ℝ 2 F x) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ S, ∀ y ∈ S, ‖F x - F y‖ ≤ C*‖x-y‖) ∧
      ∀ x ∈ S, ∀ v : C2, ‖v‖ ≤ 1 → ‖fderiv ℝ F x v‖ ≤ C := by
  have ct : ContinuousOn (fderiv ℝ F) S := fun x hx =>
    ((df x hx).fderiv_right (m:=1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,bd⟩ := hk.exists_bound_of_continuousOn ct
  have b (x) (hx : x ∈ S) := (bd x hx).trans (le_max_right 0 C)
  exact ⟨max 0 C,le_max_left _ _,fun x hx y hy =>
    cv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (df z hz).differentiableAt (by norm_num)) b hy hx,
    fun x hx v hv => ((fderiv ℝ F x).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (b x hx))⟩

theorem smoothTwo_rowCost (hw : Integrable w windowHaar) (hs : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (dp : 0 ≤ D) (lip : ∀ x ∈ S, ∀ y ∈ S, ‖P x - P y‖ ≤ D*‖x-y‖)
    (df : ∀ x ∈ S, DifferentiableAt ℝ P x) (bd : ∀ x ∈ S, ∀ v : C2, ‖v‖ ≤ 1 → ‖fderiv ℝ P x v‖ ≤ D)
    (off : ∀ y ∉ S, w y = 0) (ker : ∀ y ∈ S, P y (w y) = 0)
    {x v : C2} (hx : x ∈ S) (hv : ‖v‖ ≤ 1) :
    rowCost P (smoothTwo w κ) v x ≤
      (4*D^2+1) * (chartMollify (fun y => ‖w y‖) (jetKernelCost κ) x)^2 := by
  have e := smoothTwo_symbol hw hs hc dp lip off ker hx hv
  have m := smoothTwo_bound hw hs hc x
  let W := smoothTwo w κ
  let T := chartMollify (fun y => ‖w y‖) (jetKernelCost κ) x
  have a : ‖fderiv ℝ P x v (W x)‖ ≤ D*T :=
    ((fderiv ℝ P x v).le_opNorm _).trans (mul_le_mul
      (bd x hx v hv) m (norm_nonneg _) dp)
  have z : ‖fderiv ℝ (fun y => P y (W y)) x v‖ ≤ 2*D*T := by
    have dw := (smoothTwo_regular hw.locallyIntegrable hs hc).differentiable (by simp) x
    rw [fderiv_clm_apply (df x hx) dw]
    simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
    apply (norm_add_le _ _).trans
    change ‖P x (fderiv ℝ W x v)‖ ≤ D*T at e
    linarith only [e,a]
  unfold rowCost
  exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) z 2)
    (pow_le_pow_left₀ (norm_nonneg _) m 2)).trans_eq (by unfold T;ring)

end Ricci5.Kummer.Forms.IndependentMarking
