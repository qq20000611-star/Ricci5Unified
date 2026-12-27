import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! Passage from the axial scale estimates in the assembled metric to the
vanishing of its rescaled second fundamental form. -/

noncomputable section
open Filter Topology
namespace Ricci5

def capNormalError (a L : ℝ) : ℝ := a/L + a ^ (8/5 : ℝ)/L^2 + a^2

/-- Radius and axial length scales at the event. -/
structure AxialScales {ι : Type*} (l : Filter ι) (a : ι → ℝ) where
  weight : ι → ℝ
  slow : ι → ℝ
  order : ℕ
  radiusConstant : ℝ
  slowConstant : ℝ
  order_ge : 3 ≤ order
  radiusConstant_pos : 0 < radiusConstant
  slowConstant_pos : 0 < slowConstant
  scale_pos : ∀ᶠ t in l, 0 < a t
  weight_pos : ∀ᶠ t in l, 0 < weight t
  weight_zero : Tendsto weight l (𝓝 0)
  radius_bound : ∀ᶠ t in l, a t ≤ radiusConstant*(weight t)^order
  slow_bound : ∀ᶠ t in l, slowConstant*(weight t)^2 ≤ slow t

/-- The three component estimates use an orthonormal tangent two-frame. -/
structure CapScaleEstimates {ι : Type*} (l : Filter ι) (a h₁₁ h₂₂ h₁₂ : ι → ℝ)
    extends AxialScales l a where
  normalConstant : ℝ
  normal_bound : ∀ᶠ t in l,
    |a t*h₁₁ t| ≤ normalConstant*capNormalError (a t) (slow t) ∧
    |a t*h₂₂ t| ≤ normalConstant*capNormalError (a t) (slow t) ∧
    |a t*h₁₂ t| ≤ normalConstant*capNormalError (a t) (slow t)

private theorem cubic_scale_bounds {a L ρ A c : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hA : 0 < A)
    (hc : 0 < c) (hsize : a ≤ A*ρ^3) (hslow : c*ρ^2 ≤ L) :
    a/L ≤ (A/c)*ρ ∧ a ^ (8/5 : ℝ)/L^2 ≤ (A ^ (8/5 : ℝ)/c^2)*ρ ^ (4/5 : ℝ) := by
  have hL := lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos hρ)) hslow
  constructor
  · apply (div_le_iff₀ hL).mpr
    calc
      a ≤ A*ρ^3 := hsize
      _ = ((A/c)*ρ)*(c*ρ^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hslow (by positivity)
  · have hp : (ρ^3) ^ (8/5 : ℝ) = (ρ^2)^2*ρ ^ (4/5 : ℝ) := by
      rw [← Real.rpow_natCast_mul hρ.le, ← pow_mul, ← Real.rpow_natCast ρ (2*2), ← Real.rpow_add hρ]
      norm_num
    apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
    calc
      a ^ (8/5 : ℝ) ≤ (A*ρ^3) ^ (8/5 : ℝ) := Real.rpow_le_rpow ha.le hsize (by norm_num)
      _ = ((A ^ (8/5 : ℝ)/c^2)*ρ ^ (4/5 : ℝ))*(c*ρ^2)^2 := by
        rw [Real.mul_rpow hA.le (pow_nonneg hρ.le _), hp]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hslow _) (by positivity)

namespace CapScaleEstimates
variable {ι : Type*} {l : Filter ι} {a h₁₁ h₂₂ h₁₂ : ι → ℝ}
  (s : CapScaleEstimates l a h₁₁ h₂₂ h₁₂)

private theorem cubic : ∀ᶠ t in l, a t ≤ s.radiusConstant*(s.weight t)^3 := by
  filter_upwards [s.radius_bound, s.weight_pos, s.weight_zero.eventually_lt_const zero_lt_one] with t h hp h1
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le h1.le s.order_ge) s.radiusConstant_pos.le)

include s in
theorem radius_zero : Tendsto a l (𝓝 0) := by
  apply squeeze_zero' (s.scale_pos.mono fun _ h => h.le) s.cubic
  simpa using (s.weight_zero.pow 3).const_mul s.radiusConstant

theorem normal_error_zero : Tendsto (fun t => capNormalError (a t) (s.slow t)) l (𝓝 0) := by
  have hb := (s.scale_pos.and (s.weight_pos.and (s.cubic.and s.slow_bound))).mono
    (fun t h => cubic_scale_bounds h.1 h.2.1 s.radiusConstant_pos s.slowConstant_pos h.2.2.1 h.2.2.2)
  have hL : ∀ᶠ t in l, 0 < s.slow t := (s.weight_pos.and s.slow_bound).mono fun _ h =>
    lt_of_lt_of_le (mul_pos s.slowConstant_pos (sq_pos_of_pos h.1)) h.2
  have hr : Tendsto (fun t => a t/s.slow t) l (𝓝 0) := squeeze_zero'
    ((s.scale_pos.and hL).mono fun _ h => div_nonneg h.1.le h.2.le) (hb.mono fun _ h => h.1)
    (by simpa using s.weight_zero.const_mul (s.radiusConstant/s.slowConstant))
  have hp : Tendsto (fun t => (s.weight t) ^ (4/5 : ℝ)) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (4/5:ℝ) ≠ 0)] using
      ((Real.continuous_rpow_const (by norm_num : 0 ≤ (4/5:ℝ))).tendsto 0).comp s.weight_zero
  have hω : Tendsto (fun t => (a t) ^ (8/5 : ℝ)/(s.slow t)^2) l (𝓝 0) := squeeze_zero'
    (s.scale_pos.mono fun _ h => div_nonneg (Real.rpow_nonneg h.le _) (sq_nonneg _))
    (hb.mono fun _ h => h.2)
    (by simpa using hp.const_mul (s.radiusConstant ^ (8/5:ℝ)/s.slowConstant^2))
  simpa [capNormalError] using (hr.add hω).add (s.radius_zero.pow 2)

theorem normal_component_zero (h : ι → ℝ)
    (hb : ∀ᶠ t in l, |a t*h t| ≤ s.normalConstant*capNormalError (a t) (s.slow t)) :
    Tendsto (fun t => a t*h t) l (𝓝 0) := by
  apply squeeze_zero_norm' hb
  simpa using s.normal_error_zero.const_mul s.normalConstant

end CapScaleEstimates
end Ricci5
