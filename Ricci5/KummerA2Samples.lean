import Ricci5.KummerA2Weighted

/-! # Weighted source estimates inside a Gaussian convolution at one scale -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {r : Radius} {T a θ M b L : ℝ} {F : Field} {z : Y}

theorem radius_lag (e : r.ρ z.2 + b ≤ L) (y : Y) :
    r.ρ z.2 + b * size y ≤ L * size y :=
  calc
    _ ≤ (r.ρ z.2 + b)*size y := by
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right (r.nn _) (size_one _)) _
    _ ≤ _ := mul_le_mul_of_nonneg_right e (size_pos _).le

namespace Weighted
variable (f : Weighted r T a θ M F)
include f

theorem sample_bound (d : 0 < b) (e : r.ρ z.2 + b ≤ L) (y : Y) :
    |sample b F z y| ≤ M * L^(1+θ) * size y ^ 2 := by
  have m := f.nn
  have n := r.nn z.2
  have u := size_pos y
  have q := f.exp.source
  have j := (r.shift (sample_pair d z y)).trans (radius_lag e y)
  have l : 0 < L := by linarith
  apply (f.point _).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (r.nn _) j q.le) m).trans
  rw [Real.mul_rpow l.le u.le,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (size_rpow f.exp.theta.two.le y) (by positivity)

theorem frozen_bound (d : 0 < b) (e : r.ρ z.2 + b ≤ L) (y : Y) :
    |sample b F z y - sample b (freeze F z.2) z y| ≤
      M * L^(1+θ-a) * b^a * size y ^ 2 := by
  have m := f.nn
  have n := r.nn z.2
  have u := size_pos y
  have q := f.exp.weight
  have j := radius_lag e y
  have l : 0 < L := by linarith
  apply (f.frozen_pair d z y).trans
  have g := Real.rpow_le_rpow (by positivity) j q.le
  calc
    _ ≤ M * (L * size y)^(1+θ-a) * (b * size y)^a := by gcongr
    _ = M * L^(1+θ-a) * b^a * (size y^(1+θ-a) * size y^a) := by
      rw [Real.mul_rpow l.le u.le,Real.mul_rpow d.le u.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (size_rpow_prod (by linarith [f.exp.lt]) y) (by positivity)
end Weighted

end Ricci5.Kummer.AxisHeat
