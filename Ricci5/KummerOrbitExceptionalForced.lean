import Ricci5.KummerOrbitExceptionalSource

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

variable {w : C2 → Two} {κ G : C2 → ℝ} {S : Set C2} {P : C2 → WedgeRows} {D : ℝ}
  {f : Fin 3 → C2 → ℝ}

theorem forced_symbol (hw : Integrable w windowHaar) (hs : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (dp : 0 ≤ D)
    (lip : ∀ x ∈ S, ∀ y ∈ S, ‖P x - P y‖ ≤ D*‖x-y‖)
    (mg : MemLp G 2 windowHaar) (major : ∀ y, ‖w y‖ ≤ G y)
    (fe : ∀ j, MemLp (f j) 2 windowHaar ∧ EqOn (f j) (fun y => P y (w y) j) S)
    {x v : C2} (hx : x ∈ S) (hv : ‖v‖ ≤ 1) (sub : tsupport (fun y => κ (x-y)) ⊆ S)
    (j : Fin 3) :
    ‖P x (fderiv ℝ (smoothTwo w κ) x v) j - chartMollify (f j) (jetKernelDir κ v) x‖ ≤
      D * chartMollify G (jetKernelCost κ) x := by
  obtain ⟨ct,cp,nn⟩ := jetKernelCost_properties hs hc
  have it := chartMollify_int (mg.locallyIntegrable (by norm_num)) ct cp x
  have cd : Continuous (jetKernelDir κ v) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have i := smoothTwo_int hw.locallyIntegrable cd (hc.fderiv_apply ℝ v) x
  have k := chartMollify_int ((fe j).1.locallyIntegrable (by norm_num)) cd (hc.fderiv_apply ℝ v) x
  let L := (ContinuousLinearMap.proj j : Period →L[ℝ] ℝ).comp (P x)
  rw [smoothTwo_derivative hw hs hc]
  change ‖L (∫ y, jetKernelDir κ v (x-y) • w y ∂windowHaar) - _‖ ≤ _
  rw [←L.integral_comp_comm i,chartMollify_eval,chartMollify_eval,←integral_sub
    (L.integrable_comp i) k,←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono ((L.integrable_comp i).sub k).norm (it.const_mul D)
  intro y
  have gy := (norm_nonneg _).trans (major y)
  dsimp only [Pi.sub_apply]
  rw [map_smul,smul_eq_mul,mul_comm (f j y),←mul_sub,norm_mul]
  by_cases hy : y ∈ S
  · have dd : ‖jetKernelDir κ v (x-y)‖ ≤ ‖fderiv ℝ κ (x-y)‖ :=
      ((fderiv ℝ κ (x-y)).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
    have pw : ‖L (w y) - f j y‖ ≤ D*‖x-y‖*G y := by
      rw [(fe j).2 hy]
      exact (norm_le_pi_norm ((P x - P y) (w y)) j).trans
        (((P x - P y).le_opNorm _).trans
          (mul_le_mul (lip x hx y hy) (major y) (norm_nonneg _) (by positivity)))
    apply (mul_le_mul dd pw (norm_nonneg _) (norm_nonneg _)).trans
    unfold jetKernelCost
    linarith only [mul_nonneg dp (mul_nonneg gy (abs_nonneg (κ (x-y))))]
  · have e := reflected_kernel_deriv hs x y v
    rw [fderiv_of_notMem_tsupport ℝ (mt (@sub y) hy),_root_.zero_apply] at e
    rw [neg_eq_zero.mp e.symm,norm_zero,zero_mul]
    exact mul_nonneg dp (mul_nonneg gy (nn _))

theorem forced_rowCost (hw : Integrable w windowHaar) (mw : MemLp w 2 windowHaar)
    (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (dp : 0 ≤ D)
    (lip : ∀ x ∈ S, ∀ y ∈ S, ‖P x - P y‖ ≤ D*‖x-y‖)
    (df : ∀ x ∈ S, DifferentiableAt ℝ P x) (bd : ∀ x ∈ S, ∀ v : C2, ‖v‖ ≤ 1 → ‖fderiv ℝ P x v‖ ≤ D)
    (mg : MemLp G 2 windowHaar) (major : ∀ y, ‖w y‖ ≤ G y)
    (fe : ∀ j, MemLp (f j) 2 windowHaar ∧ EqOn (f j) (fun y => P y (w y) j) S)
    {x v : C2} (hx : x ∈ S) (hv : ‖v‖ ≤ 1) (sub : tsupport (fun y => κ (x-y)) ⊆ S)
    (fb : ∀ j, |chartMollify (f j) (jetKernelDir κ v) x| ≤
      sourceConstant * chartMollify G (jetKernelCost κ) x) :
    rowCost P (smoothTwo w κ) v x ≤
      ((2*D+sourceConstant)^2+1) * (chartMollify G (jetKernelCost κ) x)^2 := by
  let W := smoothTwo w κ
  let T := chartMollify G (jetKernelCost κ) x
  obtain ⟨ct,cp,nn⟩ := jetKernelCost_properties hs hc
  have m : ‖W x‖ ≤ T := (smoothTwo_bound hw hs hc x).trans ((le_abs_self _).trans
    (chartMollify_compare mw.norm mg (fun y => by rw [abs_norm]; exact major y)
      ct cp ct cp (fun y => (abs_of_nonneg (nn y)).le) x))
  have tn := (norm_nonneg _).trans m
  have sn := sourceConstant_nonneg
  have e : ‖P x (fderiv ℝ W x v)‖ ≤ (D+sourceConstant)*T := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    rw [add_mul]
    apply (norm_le_norm_sub_add _ (chartMollify (f j) (jetKernelDir κ v) x)).trans
    exact add_le_add (forced_symbol hw hs hc dp lip mg major fe hx hv sub j)
      (by rw [Real.norm_eq_abs]; exact fb j)
  have a : ‖fderiv ℝ P x v (W x)‖ ≤ D*T :=
    ((fderiv ℝ P x v).le_opNorm _).trans (mul_le_mul
      (bd x hx v hv) m (norm_nonneg _) dp)
  have z : ‖fderiv ℝ (fun y => P y (W y)) x v‖ ≤ (2*D+sourceConstant)*T := by
    have dw := (smoothTwo_regular hw.locallyIntegrable hs hc).differentiable (by simp) x
    rw [fderiv_clm_apply (df x hx) dw]
    simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
    apply (norm_add_le _ _).trans
    linarith only [e,a]
  unfold rowCost
  exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) z 2)
    (pow_le_pow_left₀ (norm_nonneg _) m 2)).trans_eq (by unfold T;ring)

end Ricci5.Kummer.Forms.IndependentMarking
