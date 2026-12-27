import Ricci5.KummerSpatialMatrix

/-! # The tensor curvature term in the transverse Lichnerowicz equation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

variable (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem turn_lower (i j k l : Fin 4) :
    G a x (Rm a x (basis a l x) (basis a i x) (basis a j x)) (basis a k x) =
      Rframe a (x 0) i l j k := by
  have m := (regular_EH ha hx).metric
  rw [←lower_basis ha hx]
  change (spatial (G a) x).val (riem (spatial (G a) x) (B a x) _ _ _) _ =
    (spatial (G a) x).val (riem (spatial (G a) x) (B a x) _ _ _) _
  rw [skew₁,map_neg,_root_.neg_apply]
  exact neg_eq_iff_eq_neg.mpr (m.skew₂ _ _ _ _)

theorem pair_lower (i j k l : Fin 4) :
    G a x (Rm a x (basis a l x) (basis a i x) (basis a j x)) (basis a k x) =
      Rframe a (x 0) j k i l := by
  rw [←lower_basis ha hx]
  exact (regular_EH ha hx).metric.pair _ _ _ _

theorem action_sum (H : Space4 → Form Space4) (i j : Fin 4) :
    rmAct (orth ha hx) (spatial (G a) x) (B a x) (spatial H x) (basis a i x) (basis a j x) =
      ∑ k, ∑ l, project a H x k l *
        G a x (Rm a x (basis a l x) (basis a i x) (basis a j x)) (basis a k x) := by
  have m : (spatial (G a) x).Metric (B a x) := (regular_EH ha hx).metric
  exact Green.action_orthogonal (a:=orth ha hx) m (raise ha hx) _ _ _

theorem action (H : Space4 → Form Space4) (i j : Fin 4) :
    rmAct (orth ha hx) (spatial (G a) x) (B a x) (spatial H x) (basis a i x) (basis a j x) =
      curvatureAction a (x 0) (project a H x) j i := by
  rw [action_sum ha hx]
  simp only [turn_lower ha hx,Rframe,curvatureAction,Matrix.of_apply,mul_comm]

theorem action_symm (s : Mark.Symm (H x)) (i j : Fin 4) :
    rmAct (orth ha hx) (spatial (G a) x) (B a x) (spatial H x) (basis a i x) (basis a j x) =
      curvatureAction a (x 0) (project a H x) i j := by
  rw [action_sum ha hx,Finset.sum_comm]
  simp only [pair_lower ha hx,Rframe,curvatureAction,Matrix.of_apply,project_apply]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [s,mul_comm]

end Ricci5.Spatial
