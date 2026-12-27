import Ricci5.KummerA2Reconstruction

/-! # An auxiliary telescoping term retained only where the heat packet was unchanged -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def edgeCost := 64 * (mass R 2 / μ₀)
theorem edgeCost_nn : 0 ≤ edgeCost :=
  mul_nonneg (by norm_num) (div_nonneg (mass_nn _ _) mass_pos.le)

def retained (r : Radius) (F : Field) (b : ℝ) (z : Y) : ℝ :=
  if r.ρ z.2 < b then approx b F z else 0

def defect (r : Radius) (F : Field) (b : ℝ) (z : Y) :=
  P (reconstruction r F b) z - (retained r F (b/2) z - retained r F b z)

variable {r : Radius} {T a θ M b B : ℝ} {F : Field} {z : Y}

namespace Weighted
variable (f : Weighted r T a θ M F)
include f

theorem edge_estimate (d : 0 < b) (s : r.ρ z.2 ≤ 3*b) :
    |approx b F z| ≤ edgeCost * M * b^(1+θ) := by
  have u := f.sample_bound d (z:=z) (L:=8*b) (by linarith)
  have v := bandR.kernel.estimate b z F _ u
  have m := f.nn
  have p := mass_pos
  have c := mass_nn R 2
  rw [approx,abs_div,abs_of_pos p]
  apply (div_le_div_of_nonneg_right v p.le).trans
  have j := eight_bound f.exp.theta.two.le d
  calc
    _ ≤ M * (64*b^(1+θ)) * mass R 2 / μ₀ := by gcongr
    _ = _ := by unfold edgeCost; ring

theorem retained_bound (d : 0 < b) (z : Y) :
    |retained r F b z| ≤ edgeCost * M * b^(1+θ) := by
  unfold retained
  split
  · exact f.edge_estimate d (by linarith)
  rw [abs_zero]
  exact mul_nonneg (mul_nonneg edgeCost_nn f.nn) (by positivity)

theorem retained_lim (d : 0 < B) (z : Y) :
    Tendsto (fun n => retained r F (scale B n) z) atTop (𝓝 0) := by
  have h := ((Real.continuous_rpow_const f.exp.source.le).tendsto 0).comp (scale_lim B)
  simp only [Function.comp_def,Real.zero_rpow f.exp.source.ne'] at h
  have l := h.const_mul (edgeCost*M)
  rw [mul_zero] at l
  refine squeeze_zero_norm ?_ l
  intro n
  rw [Real.norm_eq_abs]
  exact f.retained_bound (scale_pos d n) z
end Weighted

end Ricci5.Kummer.AxisHeat
