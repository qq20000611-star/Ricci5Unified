import Ricci5.KummerA2Defect

/-! # The remaining terms are confined to scales at most twice the distance to the axis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def defectCost := 6 * rebuildCost + 2 * edgeCost
theorem defectCost_pos : 0 < defectCost := by
  have := rebuildCost_pos
  have := edgeCost_nn
  unfold defectCost
  positivity

variable {r : Radius} {T a θ M b : ℝ} {F : Field} {z : Y}

theorem defect_zero (f : Data F) (d : 0 < b) (e : 2*r.ρ z.2 < b) :
    defect r F b z = 0 := by
  have x : r.ρ z.2 < b/2 := by linarith
  have y : r.ρ z.2 < b := by linarith
  have t : P (reconstruction r F b) z = P (piece b F) z := by
    simp only [P,rebuild_in d f y]
  rw [defect,t,piece_equation d f,retained,retained,ite_eq_left x,ite_eq_left y,sub_self]

namespace Weighted
variable (f : Weighted r T a θ M F)
include f

theorem rebuild_two {w : Word} (l : degree w = 2) (d : 0 < b) (z : Y) :
    |reconstruction r F b w z| ≤ rebuildCost * M * b^(1+θ) := by
  have j := f.graded w (by omega) b d z
  rwa [orders,l,Nat.cast_ofNat,Nat.cast_ofNat,
    show (3:ℝ)+θ-2=1+θ by ring] at j

theorem rebuild_operator (d : 0 < b) (z : Y) :
    |P (reconstruction r F b) z| ≤ 6 * rebuildCost * M * b^(1+θ) := by
  have l := f.rebuild_two degree_dt d z
  have k := (Finset.abs_sum_le_sum_abs (fun i => reconstruction r F b (second i) z)
    Finset.univ).trans (Finset.sum_le_sum (fun i _ => f.rebuild_two (degree_second i) d z))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at k
  exact (abs_sub _ _).trans ((add_le_add l k).trans (by ring_nf; exact le_rfl))

theorem defect_bound (d : 0 < b) (z : Y) :
    |defect r F b z| ≤ defectCost * M * b^(1+θ) := by
  have j := f.retained_bound (b:=b/2) (by positivity) z
  have c := mul_nonneg edgeCost_nn f.nn
  have u := j.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by positivity) (show b/2 ≤ b by linarith) f.exp.source.le) c)
  unfold defect
  apply (abs_sub _ _).trans
  apply (add_le_add (f.rebuild_operator d z)
    ((abs_sub _ _).trans (add_le_add u (f.retained_bound d z)))).trans_eq
  unfold defectCost
  ring
end Weighted

end Ricci5.Kummer.AxisHeat
