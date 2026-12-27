import Ricci5.KummerA2Separated

/-! # A fundamental cell bound for the five-dimensional product -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

namespace ProductLattice

theorem axis_cell {c : ℝ} (p : 0 < c) (t : ℝ) :
    ∃ k : ℤ, ‖t-k*c‖ ≤ c := by
  let k := ⌊t/c⌋
  have u : (k:ℝ) * c ≤ t := (le_div_iff₀ p).mp (Int.floor_le _)
  have e : t < ((k:ℝ)+1) * c := (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)
  refine ⟨k,?_⟩
  rw [Real.norm_of_nonneg (sub_nonneg.mpr u)]
  linarith

theorem norm_bound {x : E} {D : ℝ} (p : 1 ≤ D) (a : ‖x 0‖ ≤ D)
    (b : ‖tail x‖ ≤ D) : ‖x‖ ≤ 5 * D := by
  have d := zero_le_one.trans p
  rw [PiLp.norm_eq_of_L2,Real.sqrt_le_left (by positivity)]
  calc
    _ ≤ ∑ _ : Ix, D^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      cases i using Fin.cases with
      | zero => exact a
      | succ i => exact (norm_le_pi_norm (tail x) i).trans b
    _ ≤ (5 * D)^2 := by
      simp [Ix]
      nlinarith [sq_nonneg D]

variable (L : Submodule ℤ Fiber) [DiscreteTopology L] [IsZLattice ℝ L] {c : ℝ}
theorem bounded (p : 0 < c) :
    ∃ D ≥ 1, ∀ x, ∃ v ∈ periods L c, ‖x-v‖ ≤ D := by
  obtain ⟨R,h,g⟩ := cell L
  have a := h.trans (le_max_left R c)
  refine ⟨5*max R c,by linarith,?_⟩
  intro x
  obtain ⟨k,u⟩ := axis_cell p (x 0)
  obtain ⟨w,hv,j⟩ := g (tail x)
  refine ⟨join (k*c) w,⟨⟨k,join_zero _ _⟩,by simpa using hv⟩,norm_bound a ?_ ?_⟩
  · simpa using u.trans (le_max_right R c)
  simpa using j.trans (le_max_left R c)

end ProductLattice

end Ricci5.Kummer.AxisHeat
