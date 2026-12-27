import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The spatial part of Appendix A7. All integrals refer to a single
time slice. The entropy estimate retains the scalar potential. -/

noncomputable section
open MeasureTheory Set
namespace Ricci5

def squareMass {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  ∫ x, f x ^ 2 ∂μ

/-- Entropy of the probability density f² / ∫f², expanded using f ≥ 0. -/
def normalizedEntropy {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  2 * (∫ x, f x ^ 2 * Real.log (f x) ∂μ) / squareMass μ f - Real.log (squareMass μ f)

private theorem log_tangent_bound {u b : ℝ} (hu : 0 ≤ u) (hb : 0 < b) :
    Real.log b * u^2 + u^2 - b*u ≤ u^2 * Real.log u := by
  obtain rfl | hu := hu.eq_or_lt
  · simp
  have h := Real.log_le_sub_one_of_pos (div_pos hb hu)
  rw [Real.log_div hb.ne' hu.ne'] at h
  have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg u)
  have hdiv : (b/u-1)*u^2 = b*u-u^2 := by field_simp
  rw [hdiv] at hmul
  linarith

/-- Lower entropy bound from the tangent line to log, including zeros of f. -/
theorem normalizedEntropy_lower {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (h0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hi : Integrable f μ) (hi2 : Integrable (fun x => f x^2) μ)
    (hilog : Integrable (fun x => f x^2 * Real.log (f x)) μ)
    (hm : 0 < ∫ x, f x ∂μ) (he : 0 < squareMass μ f) :
    Real.log (squareMass μ f) - 2*Real.log (∫ x, f x ∂μ) ≤ normalizedEntropy μ f := by
  let e := squareMass μ f
  let m := ∫ x, f x ∂μ
  let b := e/m
  have hb : 0 < b := div_pos he hm
  have hl := integral_mono_ae (((hi2.const_mul (Real.log b)).add hi2).sub (hi.const_mul b))
    hilog (h0.mono fun x hx => log_tangent_bound hx hb)
  simp only [Pi.sub_apply, Pi.add_apply] at hl
  rw [integral_sub (f := fun x => Real.log b * f x^2 + f x^2)
    ((hi2.const_mul _).add hi2) (hi.const_mul _),
    integral_add (hi2.const_mul _) hi2, integral_const_mul, integral_const_mul] at hl
  change Real.log b * e + e - b*m ≤ _ at hl
  have hbm : b*m = e := div_mul_cancel₀ e hm.ne'
  rw [hbm, add_sub_cancel_right, show b = e/m from rfl, Real.log_div he.ne' hm.ne'] at hl
  change Real.log e - 2*Real.log m ≤ 2*_ / e - Real.log e
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ he).mpr
  linarith

def nashConstant (S : ℝ) : ℝ := Real.exp ((2/5 : ℝ)*(S+1))

/-- Optimize the free scale τ at e/Q. The hypotheses have no Nash constant. -/
theorem nash_of_entropy {E M Q S ent : ℝ} (he : 0 < E) (hm : 0 < M) (hq : E ≤ Q)
    (hlower : Real.log E - 2*Real.log M ≤ ent)
    (hupper : ∀ τ ∈ Ioc (0:ℝ) 1, ent ≤ τ*Q/E - (5/2)*Real.log τ + S) :
    E ^ (7/5 : ℝ) ≤ nashConstant S * Q * M ^ (4/5 : ℝ) := by
  have hQ := he.trans_le hq
  have hτ := hupper (E/Q) ⟨div_pos he hQ, (div_le_one hQ).mpr hq⟩
  rw [div_mul_cancel₀ E hQ.ne', div_self he.ne', Real.log_div he.ne' hQ.ne'] at hτ
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos he _)
    (mul_pos (mul_pos (Real.exp_pos _) hQ) (Real.rpow_pos_of_pos hm _))).mp
  rw [Real.log_rpow he, Real.log_mul (mul_pos (Real.exp_pos _) hQ).ne'
    (Real.rpow_pos_of_pos hm _).ne', Real.log_mul (Real.exp_pos _).ne' hQ.ne',
    Real.log_exp, Real.log_rpow hm]
  linarith

end Ricci5
