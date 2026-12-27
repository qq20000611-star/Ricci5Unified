import Ricci5.KummerB4Shape

/-! # The time twist and the mixed component of the axis gauge -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace SliceData
variable {z : SliceData I X}
namespace Bounds
variable (h : z.Bounds d m) (p : Small l)
include h
include p

theorem shift_value :
    H d (l*m) (fun i => (z.shifted l i).β) := h.shear.fst.atScale p.nonneg

theorem shift_axis :
    H d (l*m) (fun i => (z.shifted l i).d axis) := by
  have u := (h.shear.snd.fst.at_const axis).atScale p.square.nonneg
  refine (u.mono (u:=l*m) ?_).congr (fun i => ?_)
  · intro i
    exact mul_le_mul_of_nonneg_right (p.sq i) (h.nonneg i)
  · simp [shifted,Shift.slow_d,sq,smul_smul]; rfl

omit p in
theorem leaf : H d 1 (fun i => (z.stretched l i).leaf.val) := by
  simp only [stretched,Jet.slow_leaf]
  exact h.slice.left.smooth (P:=fun g => g.leaf.val) (by fun_prop)

theorem mixed {e : I → ℝ} {u t : Points I → ℝ} (a : H d e u) (b : H d e t) (x : X) :
    H d (l^2*m + e*(l*m)) (fun i =>
      (z.stretched l i).leaf.val (z.twist l i) x -
        (z.stretched l i).leaf.val
          (u i • (z.shifted l i).d axis + t i • (z.shifted l i).β) x) := by
  have y := a.smul (h.shift_axis p)
  have f := b.smul (h.shift_value p)
  have k := h.force.atScale p.square.nonneg
  have n := (h.leaf (l:=l)).apply_left k
  have r := (h.leaf (l:=l)).apply_left (y.add f)
  exact ((n.at_const x).add' (r.at_const x).neg).congr fun _ => (sub_eq_add_neg _ _).symm
end Bounds

end SliceData

end Ricci5.Kummer.Residual
