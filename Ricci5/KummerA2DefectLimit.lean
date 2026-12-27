import Ricci5.KummerA2DefectBound

/-! # Identification of the sum of defects with the heat operator on the reconstruction -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {r : Radius} {T a θ M B : ℝ} {F : Field} {z : Y}

theorem low_defect (r : Radius) (F : Field) (B : ℝ) (n : ℕ) (z : Y) :
    ∑ i ∈ Finset.range n, defect r F (scale B i) z =
      P (low B (reconstruction r F) n) z -
        (retained r F (scale B n) z - retained r F B z) := by
  simp only [defect,←scale_succ,Finset.sum_sub_distrib,low_operator]
  have e := Finset.sum_range_sub (fun i => retained r F (scale B i) z) n
  rw [scale_zero,Finset.sum_sub_distrib] at e
  rw [e]

namespace Weighted
variable (f : Weighted r T a θ M F) (d : 0 < B)
include f d

theorem rebuild_lim (z : Y) :
    Tendsto (fun n => P (low B (reconstruction r F) n) z)
      atTop (𝓝 (P (whitney r B F) z)) :=
  ((f.rebuildSum (w:=dt) d (by simp)).lim z).sub
    (tendsto_finsetSum _ (fun i _ => (f.rebuildSum (w:=second i) d (by simp)).lim z))

theorem defect_lim (t : z.1 ≤ B^2) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, defect r F (scale B i) z) atTop
      (𝓝 (P (whitney r B F) z)) := by
  have x : retained r F B z = 0 := by simp [retained,first_past d f.rough.past z t]
  simp only [low_defect,x,sub_zero]
  simpa only [sub_zero] using! (f.rebuild_lim d z).sub (f.retained_lim d z)

theorem defect_eq (t : z.1 ≤ B^2) :
    P (whitney r B F) z = ∑' i, defect r F (scale B i) z := by
  have s : Summable (fun i => defect r F (scale B i) z) := by
    apply Summable.of_norm_bounded ((geo_summable d f.exp.source).mul_left (defectCost*M))
    intro i
    rw [Real.norm_eq_abs]
    exact f.defect_bound (scale_pos d i) z
  exact tendsto_nhds_unique (f.defect_lim d t) s.hasSum.tendsto_sum_nat
end Weighted

end Ricci5.Kummer.AxisHeat
