import Ricci5.KummerFirstOrderYoung

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A derivative of a variable coefficient times a mollified L² function.
The difference of the coefficients cancels the extra inverse length in
the derivative of the kernel. -/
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

open scoped Convolution
open ContinuousLinearMap MeasureTheory.Measure

def jetKernelDir (κ : C2 → ℝ) (v : C2) (z : C2) := fderiv ℝ κ z v

theorem chartMollify_derivative {w κ : C2 → ℝ} (hw : LocallyIntegrable w windowHaar)
    (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (x v : C2) :
    fderiv ℝ (chartMollify w κ) x v = chartMollify w (jetKernelDir κ v) x := by
  let L : ChartDual →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hi : Integrable (fun y => w y • fderiv ℝ κ (x-y)) windowHaar :=
    (hc.fderiv ℝ).convolutionExists_right (lsmul ℝ ℝ) hw (hs.continuous_fderiv (by simp)) x
  rw [chartMollify,(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hw (hs.of_le (by simp)) x).fderiv]
  change L (∫ y, w y • fderiv ℝ κ (x-y) ∂windowHaar) = _
  rw [←L.integral_comp_comm hi]
  rfl

def jetCommutator (a w κ : C2 → ℝ) (v x : C2) :=
  fderiv ℝ (fun z => a z * chartMollify w κ z) x v -
    chartMollify (fun y => a y * w y) (jetKernelDir κ v) x

theorem jet_commute_integral {a w κ : C2 → ℝ} (ha : ContDiff ℝ ∞ a)
    (hw : LocallyIntegrable w windowHaar) (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (v x : C2) :
    let G (y : C2) := a x * (w y * jetKernelDir κ v (x-y)) +
      (w y * κ (x-y)) * fderiv ℝ a x v - (a y * w y) * jetKernelDir κ v (x-y)
    Integrable G windowHaar ∧ jetCommutator a w κ v x = ∫ y, G y ∂windowHaar := by
  intro G
  have cd : Continuous (jetKernelDir κ v) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : HasCompactSupport (jetKernelDir κ v) := hc.fderiv_apply ℝ v
  have i := (chartMollify_int hw cd hd x).const_mul (a x)
  have j := (chartMollify_int hw hs.continuous hc x).mul_const (fderiv ℝ a x v)
  have k := chartMollify_int (hw.continuous_mul ha.continuous) cd hd x
  have df : DifferentiableAt ℝ (chartMollify w κ) x :=
    (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hw (hs.of_le (by simp)) x).differentiableAt
  refine ⟨(i.add j).sub k,?_⟩
  have s : Integrable (fun y => a x * (w y * jetKernelDir κ v (x-y)) +
      (w y * κ (x-y)) * fderiv ℝ a x v) windowHaar := i.add j
  unfold G jetCommutator
  rw [fderiv_fun_mul (ha.differentiable (by simp) x) df,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
    smul_eq_mul,smul_eq_mul,chartMollify_derivative hw hs hc,integral_sub s k,
    integral_add i j,integral_const_mul,integral_mul_const]
  rfl

theorem jet_commute_algebra (a b u t d e D V r W : ℝ)
    (hd : |d| ≤ D*V) (he : |e| ≤ W*V) (hab : |a-b| ≤ D*r)
    (nd : 0 ≤ D) (nr : 0 ≤ r) :
    |a*(u*e) + (u*t)*d - (b*u)*e| ≤ D * V * (|u| * (|t| + r*W)) := by
  rw [show a*(u*e) + (u*t)*d - (b*u)*e = (u*t)*d + (a-b)*(u*e) by ring]
  apply (abs_add_le ..).trans
  simp only [abs_mul]
  have f := mul_le_mul_of_nonneg_left hd (mul_nonneg (abs_nonneg u) (abs_nonneg t))
  have g := mul_le_mul hab (mul_le_mul_of_nonneg_left he (abs_nonneg u))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg nd nr)
  exact (add_le_add f g).trans_eq (by ring)

theorem jet_commutator_bound {a w κ : C2 → ℝ} (ha : ContDiff ℝ ∞ a)
    (hw : MemLp w 2 windowHaar) (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    {D : ℝ} (hd : 0 ≤ D) (bd : ∀ z, ‖fderiv ℝ a z‖ ≤ D) (v x : C2) :
    |jetCommutator a w κ v x| ≤ D * ‖v‖ *
      chartMollify (fun y => |w y|) (jetKernelCost κ) x := by
  obtain ⟨ig,eq⟩ := jet_commute_integral ha (hw.locallyIntegrable (by norm_num)) hs hc v x
  obtain ⟨cs,cc,_⟩ := jetKernelCost_properties hs hc
  have iw : LocallyIntegrable (fun y => |w y|) windowHaar := by
    simpa only [Real.norm_eq_abs] using hw.norm.locallyIntegrable (by norm_num)
  have im := chartMollify_int iw cs cc x
  rw [eq,←Real.norm_eq_abs,chartMollify_eval,←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono ig.norm (im.const_mul (D * ‖v‖))
  intro y
  simp only [Real.norm_eq_abs]
  have diff : |a x - a y| ≤ D * ‖x-y‖ := by
    rw [←Real.norm_eq_abs]
    exact (convex_univ : Convex ℝ (univ : Set C2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => ha.differentiable (by simp) z) (fun z _ => bd z) (mem_univ y) (mem_univ x)
  have da : |fderiv ℝ a x v| ≤ D * ‖v‖ := by
    rw [←Real.norm_eq_abs]
    exact ((fderiv ℝ a x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (bd x) (norm_nonneg _))
  have dk : |jetKernelDir κ v (x-y)| ≤ ‖fderiv ℝ κ (x-y)‖ * ‖v‖ := by
    rw [←Real.norm_eq_abs]; exact (fderiv ℝ κ (x-y)).le_opNorm v
  exact jet_commute_algebra _ _ _ _ _ _ _ _ _ _ da dk diff hd (norm_nonneg _)

end Ricci5.Kummer.Forms.IndependentMarking
