import Ricci5.KummerDensityAffine

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! At fixed cutoff the determinant density is a quadratic polynomial in
the additive exceptional period. The polynomial gives a smooth germ for
each coordinate of the full space of periods. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Concentration

theorem period_density_polynomial {P : BackgroundScale} (sm : SmallScale P capScaleThreshold)
    {u : ℝ} (hu : u ∈ closedBall (0:ℝ) (Real.pi/2)) (y : Resolved) :
    (periodBackground P u).relativeDensity y =
      1 + (1 + u / Real.pi)^2 * (P.relativeDensity y - 1) := by
  have bound : |u| ≤ Real.pi/2 := by simpa [mem_closedBall,Real.norm_eq_abs] using hu
  have pos : 0 ≤ 1 + u / Real.pi := by
    rw [add_comm 1,← neg_le_iff_add_nonneg,le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_pos,(abs_le.mp bound).1]
  rw [period_density_affine sm hu y,
    areaCoordinate,show 4 = 2 * 2 by rfl,pow_mul,Real.sq_sqrt pos]

theorem tip_polynomial_smooth (P : BackgroundScale) (b : Tip) (y : Resolved)
    (sm : SmallScale P capScaleThreshold) {u : Tip → ℝ}
    (hu : u ∈ ball (0 : Tip → ℝ) (Real.pi/2)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Tip → ℝ => (periodBackground P (v b)).relativeDensity y) u := by
  have smooth : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun v : Tip → ℝ => 1 + (1 + v b / Real.pi)^2 * (P.relativeDensity y - 1)) u := by
    fun_prop
  apply smooth.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hu] with v hv
  apply period_density_polynomial sm
  rw [mem_closedBall,dist_zero_right]
  rw [mem_ball,dist_zero_right] at hv
  exact (norm_le_pi_norm v b).trans hv.le

end Ricci5.Kummer.RealGeometry
