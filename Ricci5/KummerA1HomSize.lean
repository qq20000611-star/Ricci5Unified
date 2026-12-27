import Ricci5.KummerA1Hom

/-! # Uniform jet amplitudes from a compact slice -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

variable {F G : Scalar} {a p q d r h c : ℝ} {z y x : Y} {i : Dir} {n : ℕ}

theorem Hom.slice (f : Hom d F) : B {y : Y | y.1 = -1} F := by
  let K := ({(-1:ℝ)} : Set ℝ) ×ˢ Metric.closedBall (0:E) 1
  have m (z : Y) (h : z.1 = -1) : z ∈ past := by change z.1 < 0; rw [h]; norm_num
  have t : ContinuousOn F K :=
    fun z e => (f.smooth z (m z e.1)).continuousAt.continuousWithinAt
  obtain ⟨M,h⟩ := (isCompact_singleton.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn t
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _),fun z e => ?_⟩
  change z.1 = -1 at e
  by_cases j : ‖z.2‖ ≤ 1
  · exact (Real.norm_eq_abs _ ▸ h z ⟨e,by simpa [Metric.mem_closedBall] using j⟩).trans
      (le_max_right _ _)
  rw [f.support _ (m z e) (by simp [width,e,lt_of_not_ge j]),abs_zero]
  exact zero_le_one.trans (le_max_left _ _)

theorem Hom.size (f : Hom d F) : Major past (fun z => width z ^ d) F := by
  obtain ⟨C,c,b⟩ := f.slice
  refine ⟨C,c,fun z e => ?_⟩
  have u := width_pos e
  have t := b _ (at_slice e)
  rw [f.scale _ (inv_pos.mpr u) _ e,Real.inv_rpow u.le,abs_mul,abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity)] at t
  exact t.trans_eq (mul_comm _ _)

theorem Hom.b (f : Hom d F) (l : 0 ≤ d) : B unitCyl F := by
  obtain ⟨C,c,h⟩ := f.size
  refine ⟨C,c,fun z e => ?_⟩
  exact (h _ (in_past e)).trans (mul_le_of_le_one_right c.le
    (Real.rpow_le_one (width_pos (in_past e)).le (width_le e) l))

end Sharp

end Ricci5.Kummer.AxisChart
