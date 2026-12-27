import Ricci5.KummerCovariantScalarDerivative

/-! # Second derivatives pass through the metric contraction -/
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

theorem hessian (a : Frame X ι) (m : ∀ p, Regular g B p)
    (d : ContDiff ℝ 2 F) (x y z : X) :
    hess0 g B (trace a B F) x y z = a.trace (B x)
      (hess (lc g B x) (dc (B x) (spatial g x)) (spatial F x) y z) := by
  have l : ContDiff ℝ 2 B := contDiff_iff_contDiffAt.mpr fun p => Spatial.reg_sharp (m p)
  have j : ContDiffAt ℝ 1 (fderiv ℝ (trace a B F)) x :=
    (regular a l d).contDiffAt.fderiv_right (by norm_num)
  have s := evald (line (j.differentiableAt one_ne_zero) y) z
  have k := differentiate a (m x) (grad_deriv (m x) d.contDiffAt z y)
  have p := s.unique (k.congr_of_eventuallyEq (Eventually.of_forall fun r =>
    grad_trace a l d (m (ray x y r)) z))
  rw [hess0,p,grad_trace a l d (m x)]
  simp only [Frame.trace,sub_apply,slotsD_apply,cov,hess_apply,Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

theorem lap_trace (a : Frame X ι) (m : ∀ p, Regular g B p)
    (d : ContDiff ℝ 2 F) (x : X) :
    lap a g B (trace a B F) x = ∑ i, rough a (spatial g x) (B x)
      (spatial F x) (a.e i) (B x (a.l i)) := by
  simp only [lap,hessian a m d,Frame.trace,rough]
  exact Finset.sum_comm

end Ricci5.CovariantScalar
