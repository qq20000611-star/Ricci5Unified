import Ricci5.KummerCovariantScalarPair

/-! # Second derivative of the length in a parallel direction -/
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

variable {e : X} (m : ∀ p, Regular g B p) (d : ContDiff ℝ 2 F) (h : ∀ p y, lc g B p y e = 0)
include m d h

theorem gradient (x y : X) :
    fderiv ℝ (normSq B F e) x y = 2 * cov g B F y x e (B x (F x e)) := by
  have l := contDiff_iff_contDiffAt.mpr fun p => Spatial.reg_sharp (m p)
  have a := evald (line (d.differentiable (by norm_num) x) y) e
  have u := pairing (m x) a a y
  simp only [ray_zero] at u
  rw [(line ((norm_regular l d e).differentiable (by norm_num) x) y).unique u]
  simp only [cov,grad_apply,h,map_zero,zero_apply,spatial,Jet.val,Jet.d]
  ring

theorem hess_norm (x y z : X) :
    hess0 g B (normSq B F e) x y z =
      2 * hess (lc g B x) (dc (B x) (spatial g x)) (spatial F x) y z e (B x (F x e)) +
      2 * cov g B F y x e (B x (cov g B F z x e)) := by
  have l := contDiff_iff_contDiffAt.mpr fun p => Spatial.reg_sharp (m p)
  have s : ContDiffAt ℝ 1 (fderiv ℝ (normSq B F e)) x :=
    (norm_regular l d e).contDiffAt.fderiv_right (by norm_num)
  have a := evald (grad_deriv (m x) d.contDiffAt z y) e
  have b := evald (line (d.differentiable (by norm_num) x) y) e
  have u := (pairing (m x) a b y).const_mul 2
  simp only [ray_zero] at u
  have r := (evald (line (s.differentiableAt one_ne_zero) y) z).unique
    (u.congr_of_eventuallyEq (Eventually.of_forall fun _ => gradient m d h _ z))
  rw [hess0,r,gradient m d h]
  simp only [cov,hess_apply,h,map_zero,zero_apply]
  simp only [grad_apply,h,map_zero,zero_apply,spatial,Jet.d,Jet.val]
  ring

end Ricci5.CovariantScalar
