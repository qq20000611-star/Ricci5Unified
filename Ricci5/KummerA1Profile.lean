import Ricci5.KummerA1HomRegular

/-! # Self-similar compact cutoffs and their coordinate multiples -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

variable {F G : Scalar} {a p q d r h c : ℝ} {z y x : Y} {i : Dir} {n : ℕ}

def kernel (d : ℝ) (z : Y) := width z^d * ball ((width z)⁻¹ • z.2)

theorem ball_zero : ball 0 = 1 := by
  have p : edge 2 = 1 := edge.one_of_mem_closedBall (by simp [Metric.mem_closedBall,edge])
  simpa [ball] using p

theorem width_power (d : ℝ) : Smooth past (fun z => width z^d) := by
  intro z e
  exact (Real.contDiffAt_rpow_const_of_ne (width_pos e).ne').comp z (width_smooth _ e)

theorem kernel_hom (d : ℝ) : Hom d (kernel d) := by
  constructor
  · intro z e
    exact (width_power d z e).mul (ball_smooth.contDiffAt.comp z
      (((width_smooth z e).inv (width_pos e).ne').smul contDiffAt_snd))
  · intro r u z e
    unfold kernel
    rw [width_δ u,Real.mul_rpow u.le (width_pos e).le, mul_assoc]
    have m : (r*width z)⁻¹ • (δ r z).2 = (width z)⁻¹ • z.2 := by
      change (r*width z)⁻¹ • r • z.2 = _
      rw [smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ u.ne',mul_one]
    rw [m]
  intro z e h
  have m : 1 ≤ ‖(width z)⁻¹ • z.2‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (width_pos e)).le,
      le_inv_mul_iff₀ (width_pos e),mul_one]
    exact h.le
  unfold kernel ball
  rw [edge_zero (Or.inr (by nlinarith)),mul_zero]

theorem Hom.coord (f : Hom d F) (i : Ix) : Hom (d+1) (F * sp i) := by
  refine ⟨f.smooth.mul (smooth_sp _ _),fun b u z e => ?_,
    fun z e h => by rw [Pi.mul_apply,f.support z e h,zero_mul]⟩
  have t : sp i (δ b z) = b*sp i z := by simp [sp,δ]
  rw [Pi.mul_apply,f.scale b u z e,t,Pi.mul_apply,Real.rpow_add u,Real.rpow_one]
  ring

end Sharp

end Ricci5.Kummer.AxisChart
