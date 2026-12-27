import Ricci5.KummerRibbonChain

/-! # The vertical commutator and the time derivative of the transverse metric -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ribbon

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X W E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : X} {p : Spin × X} {u : Stroke} {b : Spin} {H : Sheet X} {K : Sheet W}
    {ψ : Spin × X → W} {f : Spin × X → E}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ W]

variable (m : H.Regular u.value x)
include m

omit [FiniteDimensional ℝ X] in
theorem twist :
    H.twist u x = curl H (u.value,x) u.slope u.speed := by
  rw [Sheet.twist,Shift.twist,Sheet.first_at m,Sheet.slope_at m,Sheet.slope_at m,
    Sheet.shear_val,Sheet.advect_val,Sheet.mixed]
  simp only [first_eq (m.2.differentiableAt (by simp)),axis,show ∀ (y : X), q (0,y) = 0 from fun _ => rfl,up,
   ContinuousLinearMap.inr_apply,
    one_smul,zero_smul,map_zero,zero_add,ticks]
  have e (w : Spin) : flow H (u.value,x) w =
      (w,(0:X)) - (0,-H.lift (u.value,x) w) := by simp [flow,Prod.mk_sub_mk]
  simp only [curl,e,map_sub,sub_apply]
  abel

omit [FiniteDimensional ℝ X] in
theorem rate (y : Space X) :
    H.slope u x (vertical y) = -fderiv ℝ H.lift (u.value,x) (0,y.2) u.speed := by
  rw [Sheet.slope_at m,first_eq (m.2.differentiableAt (by simp))]
  simp [vertical,up,v]

theorem product_deriv (w : Spin × X) (y z : Space X) :
    fderiv ℝ H.product (u.value,x) w y z =
    fderiv ℝ H.metric (u.value,x) w y.2 z.2 := by
  have e : H.product = fun p => block 1 0 + Foliation.embed (H.metric p) :=
    funext (H.product_def)
  rw [e]
  have d := Foliation.embed.hasFDerivAt.comp (u.value,x)
    (m.1.differentiableAt (by simp)).hasFDerivAt
  exact (congrArg (fun (A : Lin (Spin × X) (Form (Space X))) => A w y z)
    (d.const_add (block 1 0)).fderiv).trans (Foliation.embed_apply _ _ _)

theorem time_block (y z : Space X) :
    H.dt u x y z - (H.back u x).d (up (H.advect u x)) y z =
    fderiv ℝ H.metric (u.value,x) (flow H (u.value,x) u.speed) y.2 z.2 := by
  change ticks H.product u x y z - first H.product u x (up _) y z = _
  rw [ticks,first_eq ((Sheet.smooth_product m).differentiableAt (by simp)),Sheet.advect_val,
    product_deriv m,product_deriv m]
  rw [←sub_apply,←sub_apply,←map_sub]
  simp [up,flow,Prod.mk_sub_mk]

end Ricci5.Ribbon
