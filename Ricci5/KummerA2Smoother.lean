import Ricci5.KummerA2Radius

/-! # A radial spatial smoothing kernel for the normal cutoffs -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def ball (x : E) := edge (2 + ‖x‖^2)

theorem ball_smooth : ContDiff ℝ ∞ ball :=
  edge.contDiff.comp (contDiff_const.add (contDiff_id.norm_sq (𝕜:=ℝ)))

def bump (z : Y) : ℝ := edge z.1 * ball z.2
def μ₁ := ∫ z, bump z

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  (edge.contDiff.comp contDiff_fst).mul (ball_smooth.comp contDiff_snd)

theorem bump_off {z : Y} (e : 1 ≤ ‖z.2‖) : bump z = 0 := by
  rw [bump,ball,edge_zero (Or.inr (show 3 ≤ 2 + ‖z.2‖^2 by nlinarith)),mul_zero]

theorem bump_kernel : Kernel bump := by
  apply compact_kernel bump_smooth
  apply HasCompactSupport.intro ((isCompact_Icc (a:=(1:ℝ)) (b:=3)).prod
    (isCompact_closedBall (0 : E) 1))
  intro z t
  by_cases e : 1 ≤ ‖z.2‖
  · exact bump_off e
  have j : z.1 ≤ 1 ∨ 3 ≤ z.1 := by
    by_contra! h
    exact t ⟨⟨h.1.le,h.2.le⟩,by simpa [Metric.mem_closedBall] using le_of_not_ge e⟩
  simp [bump,edge_zero j]

theorem bump_mass : 0 < μ₁ := by
  apply integral_pos_of_integrable_nonneg_nonzero (x:=(2,0)) bump_smooth.continuous
    (bump_kernel.zero.integrable bump_smooth.continuous.measurable)
    (fun z => mul_nonneg edge.nonneg edge.nonneg)
  have p : edge 2 = 1 := edge.one_of_mem_closedBall (by simp [Metric.mem_closedBall,edge])
  simp [bump,ball,p]

def tubeCost := upto 5 (fun w => mass (jet bump w) 0 / μ₁)
theorem tubeCost_pos : 0 < tubeCost := upto_pos _ _

end Ricci5.Kummer.AxisHeat
