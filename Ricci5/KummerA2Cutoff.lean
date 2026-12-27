import Ricci5.KummerA2Smoother
import Ricci5.KummerA2Graded

/-! # Smoothing the indicator of the twice-enlarged tube on each scale -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

namespace Radius
variable (r : Radius)

def tube (b : ℝ) (z : Y) := if r.ρ z.2 ≤ 2*b then (1:ℝ) else 0

theorem tube_bound (b : ℝ) (z : Y) : |r.tube b z| ≤ 1 := by
  unfold tube; split <;> norm_num

theorem tube_data (b : ℝ) : Data (r.tube b) := by
  refine ⟨?_,1,le_rfl,r.tube_bound b⟩
  exact Measurable.ite (measurableSet_le (r.cont.measurable.comp measurable_snd)
    measurable_const) measurable_const measurable_const

def χ : Family := fun b w z => ((b^degree w)⁻¹ * avg b (jet bump w) (r.tube b) z) / μ₁

theorem cutoff_coherent : Coherent r.χ := by
  intro b d w i z
  refine (((avg_diff (bump_kernel.jet w) (r.tube_data b) d i z).const_mul
    ((b^degree w)⁻¹)).div_const μ₁).congr_deriv ?_
  simp only [χ,degree_cons,pow_add,mul_inv,jet_cons]
  ring

theorem cutoff_estimate {w : Word} (l : degree w ≤ 5) (b : ℝ) (d : 0 < b) (z : Y) :
    |r.χ b w z| ≤ tubeCost * b^(-(degree w:ℝ)) := by
  have e := (bump_kernel.jet w).estimate b z (r.tube b) 1 (n:=0)
    (fun y => by simp only [pow_zero,one_mul]; exact r.tube_bound b _)
  rw [one_mul] at e
  have j := upto_le (fun v => mass (jet bump v) 0 / μ₁) l
  have m := bump_mass
  rw [χ,abs_div,abs_mul,abs_of_pos m,abs_of_pos (by positivity : 0 < (b^degree w)⁻¹),
    Real.rpow_neg d.le,Real.rpow_natCast,mul_comm ((b ^ degree w)⁻¹),←div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right e m.le).trans j) (by positivity)
end Radius

end Ricci5.Kummer.AxisHeat
