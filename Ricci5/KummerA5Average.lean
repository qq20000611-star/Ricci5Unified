import Ricci5.KummerA5Far

/-! # Uniform weighted bounds for all differentiated lag kernels -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

open _root_.Classical in
def decay (H : AxisHeat.Field) (n : ℕ) :=
  if h : Rapid H then (h n).choose else 1

theorem decay_nn (H : AxisHeat.Field) (n : ℕ) : 0 ≤ decay H n := by
  unfold decay; split
  · rename_i a; exact zero_le_one.trans (a n).choose_spec.1
  exact zero_le_one

theorem decay_le {H : AxisHeat.Field} (h : Rapid H) (n : ℕ) (y : Y) :
    |H y| * size y^n ≤ decay H n := by
  rw [decay,dite_eq_left h]; exact (h n).choose_spec.2 y

def farCost (p : Params) (ε : ℝ) (H : AxisHeat.Field) :=
  decay H (7+(7+p.k)) / ε^(7+p.γ)
def fee (p : Params) (c ε : ℝ) (H : AxisHeat.Field) :=
  mass H p.k * nearCost p + farCost p ε H * reach p c ^ 7

variable {p : Params} {b M ε c r : ℝ} {H : AxisHeat.Field} {u : Point} {f : Fn}

theorem farCost_nn (d : 0 < ε) (p : Params) (H : AxisHeat.Field) :
    0 ≤ farCost p ε H := div_nonneg (decay_nn _ _) (by positivity)

theorem fee_nn (d : 0 < ε) (p : Params) (c : ℝ) (H : AxisHeat.Field) :
    0 ≤ fee p c ε H := add_nonneg (mul_nonneg (mass_nn _ _) (nearCost_pos _).le)
      (mul_nonneg (farCost_nn d p H) (pow_pos (reach_pos p c) _).le)

theorem Input₁.absolute_average (a : Input₁ p c ε f M) (g : Region p c ε b r u) (h : Band H) :
    (∫ y, |H y * sample b (lifted p f) (up p u) y|) ≤ fee p c ε H * M * r^p.γ := by
  let G := sample b (lifted p f) (up p u)
  have t := h.rapid.weighted h.smooth.continuous.measurable p.k
  have s : Tempered G := a.temp.sampled g.pos _
  let A := nearCost p * M * r^p.γ
  let B := farCost p ε H * (b^7 * b^p.γ)
  have v := g.pos
  have j := g.rad
  have k := nearCost_pos p
  have e := a.nn
  have d := farCost_nn a.radius p H
  have na : 0 ≤ A := by unfold A; positivity
  have nb : 0 ≤ B := by unfold B; positivity
  have t₁ := t.mul_const A
  have t₂ := s.int.const_mul B
  refine le_trans (b:=(∫ y, |H y| * size y^p.k * A + B * damp G y)) ?_ ?_
  · apply integral_mono (s.integrable h.rapid h.smooth.continuous.measurable).abs (t₁.add t₂)
    intro y
    simp only [Pi.add_apply]
    have m := mul_nonneg (mul_nonneg (abs_nonneg (H y)) (pow_pos (size_pos y) p.k).le) na
    by_cases l : b*size y ≤ ε
    · apply le_add_of_le_of_nonneg _ (mul_nonneg nb (damp_nn _ _))
      by_cases w : y.1 ∈ AxisHeat.window
      · rw [abs_mul,mul_assoc,mul_comm (size y ^ p.k)]
        exact mul_le_mul_of_nonneg_left (a.near g (window_pos w) l) (abs_nonneg _)
      simp [h.supported y w]
    apply le_add_of_nonneg_of_le m
    exact damp_estimate (tail_decay (decay_le h.rapid _ y) g.pos a.radius (le_of_not_ge l))
  rw [integral_add t₁ t₂,integral_mul_const,integral_const_mul,fee,add_mul,add_mul]
  exact add_le_add (le_of_eq (by unfold AxisHeat.mass A; ring)) (a.damp_cost g d)

theorem Input₁.average (a : Input₁ p c ε f M) (g : Region p c ε b r u) (h : Band H) :
    |avg b H (lifted p f) (up p u)| ≤ fee p c ε H * M * r^p.γ :=
  abs_integral_le_integral_abs.trans (a.absolute_average g h)

end Ricci5.Kummer.Terminal
