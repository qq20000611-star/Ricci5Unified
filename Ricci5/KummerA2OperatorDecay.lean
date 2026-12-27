import Ricci5.KummerA2DefectLimit

/-! # Vanishing to order one plus theta on the lifted axis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {r : Radius} {T a θ M B p h C : ℝ} {F : Field} {z : Y}

theorem compact_series {g : ℝ → ℝ} (d : 0 < B) (a : 0 < p) (c : 0 ≤ C) (s : 0 ≤ h)
    (e : ∀ b, 0 < b → |g b| ≤ C*b^p) (v : ∀ b, h < b → g b = 0) :
    |∑' i, g (scale B i)| ≤ C*(geom p*h^p) := by
  rcases s.eq_or_lt with rfl|r
  · have u (i) := v (scale B i) (scale_pos d i)
    simp [u,Real.zero_rpow a.ne']
  exact fine_total (u:=fun b _ _ => g b) (w:=[]) (z:=0) d a c r e v

def operatorCost (θ : ℝ) := defectCost * geom (1+θ) * (2:ℝ)^(1+θ)
theorem operatorCost_pos {θ : ℝ} (p : Fraction θ) : 0 < operatorCost θ :=
  mul_pos (mul_pos defectCost_pos (geom_pos p.next)) (by positivity)

namespace Weighted
variable (f : Weighted r T a θ M F) (d : 0 < B)
include f d

theorem op_decay (t : z.1 ≤ B^2) :
    |P (whitney r B F) z| ≤ operatorCost θ * M * (r.ρ z.2)^(1+θ) := by
  rw [f.defect_eq d t]
  have j := compact_series (g:=fun b => defect r F b z) d f.exp.source
    (mul_nonneg defectCost_pos.le f.nn) (mul_nonneg zero_le_two (r.nn z.2))
    (fun _ g => f.defect_bound g z)
    (fun _ h => defect_zero f.rough.data ((mul_nonneg zero_le_two (r.nn z.2)).trans_lt h) h)
  apply j.trans_eq
  rw [Real.mul_rpow zero_le_two (r.nn z.2),operatorCost]
  ring

theorem op_zero (t : z.1 ≤ B^2) (j : z ∈ r.axis) :
    P (whitney r B F) z = 0 := by
  have u := f.op_decay d t
  rw [show r.ρ z.2 = 0 from j,Real.zero_rpow f.exp.source.ne',mul_zero] at u
  exact abs_nonpos_iff.mp u
end Weighted

end Ricci5.Kummer.AxisHeat
