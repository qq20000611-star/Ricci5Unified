import Ricci5.KummerCapLocalCoordinates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Complex neighborhoods of physical test points fit in the doubled
model ball, even when the test point lies on the original boundary. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm Schauder Concentration

theorem unphysical_norm_le (z : C2) : ‖unphysical z‖ ≤ ‖z‖ := by
  have a : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have b : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro j
  fin_cases j
  · exact (Complex.abs_re_le_norm _).trans a
  · exact (Complex.abs_im_le_norm _).trans a
  · change ‖z.2.re/2‖ ≤ _
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (half_le_self (abs_nonneg _)).trans ((Complex.abs_re_le_norm _).trans b)
  · change ‖z.2.im/2‖ ≤ _
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (half_le_self (abs_nonneg _)).trans ((Complex.abs_im_le_norm _).trans b)

theorem point_buffer {x : E} {h : ℝ} (hx : x ∈ closedBall (0:E) h)
    {y : C2} (hy : y ∈ ball (ComplexChart.physical x) h) :
    ∃ t ∈ closedBall (0:E) (2*h), ComplexChart.physical t = y := by
  refine ⟨x + unphysical (y - ComplexChart.physical x),?_,?_⟩
  · rw [mem_closedBall_zero_iff,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (mem_closedBall_zero_iff.mp hx)
      ((unphysical_norm_le _).trans (mem_ball_iff_norm.mp hy).le))
  · rw [map_add,physical_unphysical,add_sub_cancel]

end Ricci5.Kummer.RealGeometry
