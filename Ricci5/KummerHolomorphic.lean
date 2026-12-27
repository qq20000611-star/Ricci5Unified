import Mathlib.Analysis.Complex.Schwarz

/-! A bounded holomorphic map on a ball has controlled oscillation from
the center. The radius factor is retained for use on shrinking charts. -/
open Metric
namespace Ricci5.Kummer.RealGeometry

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {F : X → Y} {x z : X} {r M : ℝ}

theorem holomorphic_variation_ball (hr : 0 < r)
    (hd : ∀ y ∈ ball x r, DifferentiableAt ℂ F y)
    (hb : ∀ y ∈ ball x r, ‖F y‖ ≤ M) (hz : ‖z-x‖ < r) :
    r * ‖F z - F x‖ ≤ 2 * M * ‖z-x‖ := by
  have diff : DifferentiableOn ℂ F (ball x r) :=
    fun y hy => (hd y hy).differentiableWithinAt
  have maps : Set.MapsTo F (ball x r) (closedBall (F x) (2*M)) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb y hy) (hb x (mem_ball_self hr)))
  have bound := Complex.dist_le_div_mul_dist_of_mapsTo_ball diff maps
    (mem_ball_iff_norm.mpr hz)
  rw [dist_eq_norm, dist_eq_norm, div_mul_eq_mul_div] at bound
  exact (le_div_iff₀' hr).mp bound

theorem holomorphic_variation (hr : 0 < r) (hM : 0 ≤ M)
    (hd : ∀ y ∈ ball x r, DifferentiableAt ℂ F y)
    (hb : ∀ y ∈ ball x r, ‖F y‖ ≤ M) (hz : ‖z-x‖ < r/2) :
    r * ‖F z - F x‖ ≤ 4 * M * ‖z-x‖ := by
  exact (holomorphic_variation_ball hr hd hb (hz.trans (half_lt_self hr))).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) hM) (norm_nonneg _))

end Ricci5.Kummer.RealGeometry
