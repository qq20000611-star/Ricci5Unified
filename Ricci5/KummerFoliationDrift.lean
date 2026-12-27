import Ricci5.KummerFoliationSlice

/-! # Material time derivative of a moving leaf in the fixed spatial chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {H P : Space X → Form X} {W : Space X → X} {p : Space X} {x y z : X}
  {A : Space X → Sharp X} {I : Type*} [Fintype I] {f : Frame X I}

def move (H : Space X → Form X) (W : Space X → X) (p : Space X) :=
  (drift W p).firstForm (bundleJet H p)

omit [FiniteDimensional ℝ X] in
theorem regular_drift (d : ContDiffAt ℝ 2 W p) : ShiftRegular (drift W) p := by
  have k : ContDiffAt ℝ 1 (fderiv ℝ W) p := d.fderiv_right (by norm_num)
  refine ⟨(d.differentiableAt (by norm_num)).hasFDerivAt,fun v => ?_,
    d.isSymmSndFDerivAt (by norm_num)⟩
  have h := (line (k.differentiableAt one_ne_zero) v).clm_comp
    (hasDerivAt_const (0:ℝ) (up (X:=X)))
  simpa only [ContinuousLinearMap.comp_zero,add_zero,zero_add] using! h

theorem move_apply (H : Space X → Form X) (W : Space X → X) (p : Space X) (u y : X) :
    move H W p u y = (drift W p).flow (bundleJet H p) u y :=
  (drift W p).split_S _ _ _

theorem formula (d : DifferentiableAt ℝ H p) (W : Space X → X) (u y : X) :
    move H W p u y = fderiv ℝ H p axis u y - fderiv ℝ H p (up (W p)) u y -
      H p (fderiv ℝ W p (up u)) y - H p u (fderiv ℝ W p (up y)) := by
  rw [move_apply,Shift.flow,vertical_d d,vertical,vertical,Shift.n,map_sub,sub_apply,sub_apply]
  rfl

theorem rate (d : ContDiffAt ℝ 2 H p) (k : ContDiffAt ℝ 2 W p)
    (v : Space X) (x y : X) :
    HasDerivAt (fun t => move H W (ray p v t) x y)
      ((drift W p).flowD (bundleJet H p) v x y) 0 := by
  have e := ((regular_drift k).variation (stack_smooth d) v).material x (hasDerivAt_const (0:ℝ) y)
  simp only [ray_zero,Shift.flow,map_zero,sub_zero,add_zero] at e
  simp only [move_apply,Shift.flow,bundleJet]
  exact e

end Ricci5.Foliation
