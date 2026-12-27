import Ricci5.KummerA5Envelope

/-! # Gain from the separation of an arbitrary L¹ part from the event -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {b M C ε c r : ℝ} {p : Params} {y : Y} {H F : AxisHeat.Field}
  {u : Point} {f : Fn}

theorem tail_decay (a : |H y| * size y^(7+(7+p.k)) ≤ C) (d : 0 < b)
    (q : 0 < ε) (g : ε ≤ b * size y) :
    |H y| * size y^7 ≤ (C / ε^(7+p.γ)) * (b^7 * b^p.γ) := by
  have v : 0 ≤ 7+p.γ := by linarith [p.γ_pos]
  have k := Real.rpow_le_rpow q.le g v
  rw [Real.mul_rpow d.le (size_pos y).le] at k
  have t : size y^(7+p.γ) ≤ size y^(7+p.k) := by
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (size_one _)
    push_cast; unfold Params.γ; linarith [p.w_lt]
  have l := k.trans (mul_le_mul_of_nonneg_left t (by positivity))
  rw [Real.rpow_add d,Real.rpow_ofNat] at l
  rw [pow_add,←mul_assoc] at a
  have n := size_pos y
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ |H y| * size y^7)).trans
    (by
      rw [←mul_assoc (|H y| * size y^7),mul_right_comm (|H y| * size y^7)]
      exact mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ b^7 * b^p.γ))

theorem damp_estimate (l : |H y| * size y^7 ≤ C) :
    |H y * F y| ≤ C * damp F y := by
  rw [abs_mul,damp,←mul_div_assoc,le_div_iff₀ (pow_pos (size_pos _) _),mul_right_comm]
  exact mul_le_mul_of_nonneg_right l (abs_nonneg _)

theorem Input₁.damp_cost (a : Input₁ p c ε f M) (g : Region p c ε b r u)
    (h : 0 ≤ C) :
    C * (b^7 * b^p.γ) * total₁ (sample b (lifted p f) (up p u)) ≤
      C * reach p c ^ 7 * M * r^p.γ := by
  have d := g.pos
  have z := size_pos (up p u)
  have l := total₁_nn (lifted p f)
  have n := reach_pos p c
  have k := a.temp.sample_bound d (up p u)
  apply (mul_le_mul_of_nonneg_left k.2 (by positivity : 0 ≤ C * (b^7 * b^p.γ))).trans
  have j := a.nn
  have t := Real.rpow_le_rpow d.le g.small p.γ_pos.le
  calc
    _ = C * (size (up p u) + b + b^2)^7 * total₁ (lifted p f) * b^p.γ := by
      field_simp
    _ ≤ _ := by
      have := g.reach_le; have := a.mass
      gcongr

end Ricci5.Kummer.Terminal
