import Ricci5.KummerMainMargins
import Ricci5.KummerMainApertures

/-! # The logarithmic loss and the three parts of the weighted period estimate -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

theorem log_allowance {y α : ℝ} (q : 0 < y) (h : y ≤ 1) (p : 0 < α) :
    y^2 * (1+|Real.log y|) ≤ (1+α⁻¹)*y^((2:ℝ)-α) := by
  have a := Real.log_le_rpow_div (inv_pos.mpr q).le p
  rw [Real.log_inv,Real.inv_rpow q.le] at a
  have b : 1 ≤ (y^α)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (Real.rpow_le_one q.le h p.le)
  rw [abs_of_nonpos (Real.log_nonpos q.le h),Real.rpow_sub q,Real.rpow_two]
  refine (mul_le_mul_of_nonneg_left (add_le_add b a) (sq_nonneg y)).trans_eq ?_
  ring

def source (s : Setup) (l : ℝ) (u : Point) (y : ℝ) :=
  (s.ρ u/y)^s.p.α * (l^((1:ℝ)/200) * y^2 * (1+|Real.log y|) +
    y^((5:ℝ)/2)/s.L u^4 + y^4/s.L u^2)

def sourcePrice (s : Setup) (l : ℝ) :=
  (1+s.p.α⁻¹)*s.allowance (1/200) (2-s.p.α) 0 l +
    s.allowance 0 (5/2) 4 l + s.allowance 0 4 2 l

theorem source_zero (s : Setup) : Tendsto s.sourcePrice (𝓝[>] 0) (𝓝 0) := by
  unfold sourcePrice
  simpa only [mul_zero,add_zero] using
    (((allowance_zero s.regular_margin).const_mul (1+s.p.α⁻¹)).add
      (allowance_zero s.inner_margin)).add (allowance_zero s.intrinsic_margin)

theorem period_cost {y : ℝ} (h : u ∈ s.domain) (j : s.Small l) (p : 0 < y)
    (k : y ≤ 2*s.ref l u) :
    s.source l u y / (l^2 * s.ρ u^s.p.γ) ≤ s.sourcePrice l := by
  have i := scale_margin s.regular_margin h j.pos p k
  have b := scale_margin s.inner_margin h j.pos p k
  have c := scale_margin s.intrinsic_margin h j.pos p k
  norm_num at i b c
  have z := s.p.holder.pos
  have q := pos h
  have t := j.pos
  unfold source sourcePrice
  rw [mul_add,mul_add,add_div,add_div]
  refine add_le_add (add_le_add ?_ b) c
  have r := log_allowance p (by linarith [j.half h]) z
  rw [mul_assoc (l^((1:ℝ)/200))]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left r (by positivity)) (by positivity)) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left i (by positivity : 0 ≤ 1+s.p.α⁻¹))
  ring

/-- A single λ controls the whole slab, for every comparable input period
and for any prescribed positive radius in the weighted source space. -/
theorem period_small (s : Setup) {C ε : ℝ} (c : 0 ≤ C) (e : 0 < ε) :
    ∀ᶠ l in 𝓝[>] 0, s.Small l ∧ ∀ u ∈ s.domain, ∀ y : ℝ, 0 < y → y ≤ 2*s.ref l u →
      C * s.source l u y < ε*l^2*s.ρ u^s.p.γ := by
  have g := s.source_zero.const_mul C
  rw [mul_zero] at g
  filter_upwards [s.eventually_small,g.eventually (gt_mem_nhds e)] with l j h
  refine ⟨j,fun u hu y p k => ?_⟩
  have q := pos hu
  have a := j.pos
  rw [mul_assoc,← div_lt_iff₀ (by positivity : 0 < l^2*s.ρ u^s.p.γ),mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (period_cost hu j p k) c).trans_lt h

end Setup

end Ricci5.Kummer.Main
