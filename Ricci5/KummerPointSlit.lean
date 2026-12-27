import Ricci5.KummerSignedRoot
import Ricci5.EguchiHansonCenteredFrame

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! If a complex-affine fibre coordinate misses zero on a complex ball,
its range lies in the open disc centered at its initial value with
radius the initial modulus. A single logarithm branch therefore works
throughout this ball. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CenteredCap

theorem point_relative_bound {p x y : C2} {r : ℝ}
    (nz : ∀ z ∈ ball x r, (point p z).2 ≠ 0) (hy : y ∈ ball x r) :
    ‖(point p y).2 - (point p x).2‖ < ‖(point p x).2‖ := by
  have hr : 0 < r := (dist_nonneg).trans_lt (mem_ball.mp hy)
  let a := (point p x).2
  let d := (point p y).2 - a
  have a0 : a ≠ 0 := nz x (mem_ball_self hr)
  by_contra! he
  have b : ‖a‖ ≤ ‖d‖ := he
  have dp : 0 < ‖d‖ := (norm_pos_iff.mpr a0).trans_le b
  let c := -a/d
  have hc : ‖c‖ ≤ 1 := by
    rw [show c = -a/d from rfl,norm_div,norm_neg]
    exact (div_le_one dp).mpr b
  have mem : x + c • (y-x) ∈ ball x r := by
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt (mem_ball_iff_norm.mp hy)
  have equation : (point p (x + c • (y-x))).2 = a + c*d := by
    have pair : point p (x + c • (y-x)) = point p x + c • (point p y - point p x) := by
      rw [point,point,point,map_add,map_smul,map_sub,add_sub_add_left_eq_sub,add_assoc]
    rw [pair]
    rfl
  apply nz _ mem
  rw [equation,show c = -a/d from rfl,div_mul_cancel₀ _ (norm_pos_iff.mp dp),add_neg_cancel]

theorem point_slit {p x y : C2} {r : ℝ}
    (nz : ∀ z ∈ ball x r, (point p z).2 ≠ 0) (hy : y ∈ ball x r) :
    (point p y).2 / (point p x).2 ∈ Complex.slitPlane :=
  relative_slit (point_relative_bound nz hy)

end Ricci5.Kummer.RealGeometry
