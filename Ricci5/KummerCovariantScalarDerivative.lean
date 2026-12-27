import Ricci5.KummerCovariantScalarTrace

/-! # Differentiation of one covariant slot and the full metric trace -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CovariantScalar

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
   {ι : Type*} [Fintype ι] {g F H : X → Form X} {B : X → Sharp X}
   {x y z : X} {f : X → ℝ} {r t : ℝ} {A : Form X} {R : Sharp X} {V : Jet X}
   {a : Frame X ι}

def cov (g : X → Form X) (B : X → Sharp X) (F : X → Form X) (y p : X) :=
  grad (lc g B p) (spatial F p) y

theorem grad_trace (a : Frame X ι) (l : ContDiff ℝ 2 B) (d : ContDiff ℝ 2 F)
    (m : Regular g B x) (y : X) :
    fderiv ℝ (trace a B F) x y = a.trace (B x) (cov g B F y x) := by
  have b := line ((regular a l d).differentiable (by norm_num) x) y
  rw [b.unique (differentiate a m (line (d.differentiable (by norm_num) x) y))]
  apply congrArg (a.trace (B x))
  ext u v
  simp only [cov,grad_apply,sub_apply,slotsD_apply,spatial,Jet.d,Jet.val]
  ring

theorem grad_smooth (m : Regular g B x) (d : ContDiffAt ℝ 2 F x) (y : X) :
    ContDiffAt ℝ 1 (cov g B F y) x := by
  have l : ContDiffAt ℝ 1 F x := d.of_le (by norm_num)
  have r := Spatial.reg_lc m
  have n : ContDiffAt ℝ 1 (fderiv ℝ F) x := d.fderiv_right (by norm_num)
  apply Mark.linear_smooth; intro i
  apply Mark.linear_smooth; intro j
  simp only [cov,grad_apply,spatial,Jet.val,Jet.d]
  fun_prop

theorem grad_deriv (m : Regular g B x) (d : ContDiffAt ℝ 2 F x) (y z : X) :
    HasDerivAt (fun r => cov g B F y (ray x z r))
      (gradD (lc g B x) (dc (B x) (spatial g x)) (spatial F x) z y) 0 := by
  have s : ContDiffAt ℝ 1 (fderiv ℝ F) x := d.fderiv_right (by norm_num)
  have e := line ((grad_smooth m d y).differentiableAt one_ne_zero) z
  have u := line (s.differentiableAt one_ne_zero) z
  have b := line (d.differentiableAt (by norm_num)) z
  have c := m.connection z y
  refine e.congr_deriv ?_
  ext i j
  have f := ((evald (evald (evald u y) i) j).sub (evald (b.clm_apply (evald c i)) j)).sub
    ((evald b i).clm_apply (evald c j))
  simp only [ray_zero,_root_.add_apply] at f
  have r := evald (evald e i) j
  simp only [cov,grad_apply,spatial,Jet.val,Jet.d] at r
  rw [r.unique f,gradD_apply]
  simp only [Jet.val,Jet.dd,Jet.d,spatial]
  ring

end Ricci5.CovariantScalar
