import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Testing scalar components on the interior of a coordinate strip -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
open MeasureTheory
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] {Ω : Set Y}

structure Test (Ω : Set Y) where
  φ : Y → ℝ
  smooth : ContDiff ℝ 1 φ
  compact : HasCompactSupport φ
  within : tsupport φ ⊆ Ω

namespace Test
variable (T : Test Ω) (μ : Measure Y)

def dx (u : Y) (p : Y) := fderiv ℝ T.φ p u
def read (f : Y → ℝ) := ∫ p, f p * T.φ p ∂μ
def byParts (u : Y) (f : Y → ℝ) := -∫ p, f p * T.dx u p ∂μ

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem dx_cont (u : Y) : Continuous (T.dx u) :=
  (T.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem dx_compact (u : Y) : HasCompactSupport (T.dx u) := T.compact.fderiv_apply ℝ u

variable {μ} [μ.IsAddHaarMeasure] {f h : Y → ℝ}
omit [FiniteDimensional ℝ Y] in
theorem integrable (e : Continuous f) : Integrable (fun p => f p*T.φ p) μ :=
  (e.mul T.smooth.continuous).integrable_of_hasCompactSupport T.compact.mul_left

omit [FiniteDimensional ℝ Y] [BorelSpace Y] [μ.IsAddHaarMeasure] in
theorem eq (a : EqOn f h Ω) : T.read μ f = T.read μ h := by
  unfold read
  apply integral_congr_ae
  filter_upwards with x
  by_cases e : x ∈ tsupport T.φ
  · rw [a (T.within e)]
  rw [image_eq_zero_of_notMem_tsupport e,mul_zero,mul_zero]

theorem transfer (u : Y) (e : Continuous f) (l : Continuous h)
    (d : ∀ x ∈ Ω, HasLineDerivAt ℝ f (h x) x u) :
    T.read μ h = T.byParts μ u f := by
  have a : Integrable (fun p => f p * T.dx u p) μ :=
    (e.mul (T.dx_cont u)).integrable_of_hasCompactSupport (T.dx_compact u).mul_left
  have t := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ:=μ)
    (B:=ContinuousLinearMap.mul ℝ ℝ) (f:=f) (f':=h) (g:=T.φ) (g':=T.dx u) (v:=u)
    (T.integrable l) a (T.integrable e) (fun x hx => d x (T.within hx))
    (fun x _ => ((T.smooth.differentiable one_ne_zero x).hasFDerivAt).hasLineDerivAt u)
  exact (neg_eq_iff_eq_neg.mp t.symm)
end Test
end Weak

end Ricci5.Kummer.Residual
