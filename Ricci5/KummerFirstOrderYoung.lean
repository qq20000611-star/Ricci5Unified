import Ricci5.KummerFirstOrderLocalization
import Mathlib.Analysis.Calculus.ContDiff.Convolution

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A real scalar L² convolution bound for a nonnegative majorant, with
all integrals taken against the chart Haar measure. -/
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

def chartMollify (w κ : C2 → ℝ) := w ⋆[lsmul ℝ ℝ, windowHaar] κ

theorem chartMollify_eval (w κ : C2 → ℝ) (x : C2) :
    chartMollify w κ x = ∫ y, w y * κ (x-y) ∂windowHaar := rfl

theorem chartMollify_int {w κ : C2 → ℝ} (hw : LocallyIntegrable w windowHaar)
    (hs : Continuous κ) (hc : HasCompactSupport κ) (x : C2) :
    Integrable (fun y => w y * κ (x-y)) windowHaar :=
  hc.convolutionExists_right (lsmul ℝ ℝ) hw hs x

theorem chartMollify_square {w κ : C2 → ℝ} (hw : MemLp w 2 windowHaar)
    (hs : Continuous κ) (hc : HasCompactSupport κ) (hn : ∀ x, 0 ≤ κ x)
    {m : ℝ} (hm : (∫ z, κ z ∂windowHaar) ≤ m) (hp : 0 < m) (x : C2) :
    (chartMollify w κ x)^2 ≤ m * chartMollify (fun y => (w y)^2) κ x := by
  let b := chartMollify w κ x
  have h₂ : Integrable (fun y => (w y)^2) windowHaar := by
    simp only [sq]
    exact hw.integrable_mul hw
  have i₁ := chartMollify_int (hw.locallyIntegrable (by norm_num)) hs hc x
  have i₂ := chartMollify_int h₂.locallyIntegrable hs hc x
  have i₀ := (hs.integrable_of_hasCompactSupport (μ:=windowHaar) hc).comp_sub_left x
  have pt (y : C2) : (2*m*b)*(w y * κ (x-y)) ≤
      b^2 * κ (x-y) + m^2 * ((w y)^2 * κ (x-y)) := by
    linarith only [mul_nonneg (sq_nonneg (b-m*w y)) (hn (x-y))]
  have e := integral_mono (i₁.const_mul (2*m*b)) ((i₀.const_mul (b^2)).add (i₂.const_mul (m^2))) pt
  rw [integral_add' (i₀.const_mul (b^2)) (i₂.const_mul (m^2)),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_sub_left_eq_self] at e
  change 2*m*b*b ≤ b^2 * (∫ z, κ z ∂windowHaar) +
    m^2 * chartMollify (fun y => (w y)^2) κ x at e
  change b^2 ≤ _
  apply le_of_mul_le_mul_left _ hp
  linarith only [e,mul_le_mul_of_nonneg_left hm (sq_nonneg b)]

theorem chartMollify_young {w κ : C2 → ℝ} (hw : MemLp w 2 windowHaar)
    (hs : Continuous κ) (hc : HasCompactSupport κ) (hn : ∀ x, 0 ≤ κ x)
    {m : ℝ} (hm : (∫ z, κ z ∂windowHaar) ≤ m) (hp : 0 < m) :
    Integrable (fun x => (chartMollify w κ x)^2) windowHaar ∧
    (∫ x, (chartMollify w κ x)^2 ∂windowHaar) ≤ m^2 * ∫ x, (w x)^2 ∂windowHaar := by
  have h₂ : Integrable (fun y => (w y)^2) windowHaar := by
    simp only [sq]
    exact hw.integrable_mul hw
  have ik := hs.integrable_of_hasCompactSupport (μ:=windowHaar) hc
  have it : Integrable (chartMollify (fun y => (w y)^2) κ) windowHaar :=
    h₂.integrable_convolution (lsmul ℝ ℝ) ik
  have ct : Continuous (chartMollify w κ) :=
    hc.continuous_convolution_right (lsmul ℝ ℝ) (hw.locallyIntegrable (by norm_num)) hs
  have e := chartMollify_square hw hs hc hn hm hp
  have i : Integrable (fun x => (chartMollify w κ x)^2) windowHaar := by
    apply (it.const_mul m).mono' (ct.pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact e x
  refine ⟨i,(integral_mono i (it.const_mul m) e).trans ?_⟩
  rw [integral_const_mul,chartMollify,integral_convolution (lsmul ℝ ℝ) h₂ ik]
  change m * ((∫ y, (w y)^2 ∂windowHaar) * (∫ y, κ y ∂windowHaar)) ≤ _
  have n : 0 ≤ ∫ y, (w y)^2 ∂windowHaar := integral_nonneg fun _ => sq_nonneg _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm n) hp.le).trans_eq (by ring)

def jetKernelCost (κ : C2 → ℝ) (x : C2) := |κ x| + ‖x‖ * ‖fderiv ℝ κ x‖

theorem jetKernelCost_properties {κ : C2 → ℝ} (hs : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) :
    Continuous (jetKernelCost κ) ∧ HasCompactSupport (jetKernelCost κ) ∧
    ∀ z, 0 ≤ jetKernelCost κ z := by
  refine ⟨hs.continuous.abs.add (continuous_norm.mul (hs.continuous_fderiv (by simp)).norm),?_,
    fun z => add_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))⟩
  apply HasCompactSupport.intro hc.isCompact
  intro z hz
  simp [jetKernelCost,image_eq_zero_of_notMem_tsupport hz,fderiv_of_notMem_tsupport ℝ hz]

end Ricci5.Kummer.Forms.IndependentMarking
