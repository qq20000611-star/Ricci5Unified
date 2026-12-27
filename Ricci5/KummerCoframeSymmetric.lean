import Ricci5.KummerCoframeRaise

/-! # Symmetry of the corrected second derivative at the marked point -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Coframe

open Kummer.Residual
open Pencil (Positive)
variable {V W E I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] {p x y z : V} {g h : V → Form V} {F : V → V} {R S : V → Lin V V}

namespace Adapted
variable (b : Adapted F R S g h p)
include b

theorem at_base : lift F R p = fderiv ℝ F p := by
  unfold lift
  rw [b.anchored]
  rfl

theorem at_first (x y : V) : fderiv ℝ (lift F R) p x y = fderiv ℝ (fderiv ℝ F) p x y := by
  rw [b.toBasic.derivative,b.anchored,b.flat]
  simp

theorem at_operator : fderiv ℝ (lift F R) p = fderiv ℝ (fderiv ℝ F) p :=
  ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => b.at_first x y

theorem zero (x y : V) : bracket R p x y = 0 := by
  rw [bracket,b.flat]
  simp

variable [FiniteDimensional ℝ V]

theorem symmetric (a : Frame V I) (x y z : V) :
    fderiv ℝ (fderiv ℝ (lift F R)) p x y z =
      fderiv ℝ (fderiv ℝ (lift F R)) p x z y := by
  have e := line (((b.smooth a).fderiv_right (m:=1) (by norm_num)).differentiableAt
    one_ne_zero) x
  have j := line (b.frame.differentiableAt one_ne_zero) x
  have k := line ((b.base.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero) x
  have q := line ((b.curl y z).differentiableAt one_ne_zero) x
  have u := (evald (e.clm_apply (evald j y)) z).sub (evald (e.clm_apply (evald j z)) y)
  have v := k.clm_apply q
  have r := u.unique (v.congr_of_eventuallyEq
    (((ray_tendsto p x).eventually b.toBasic.near).mono fun _ d => d.skew y z))
  simp only [b.flat,b.closed,b.anchored,ray_zero,b.zero,zero_apply,map_zero,
    ContinuousLinearMap.id_apply,add_zero] at r
  exact sub_eq_zero.mp r

end Adapted

end Ricci5.Coframe
