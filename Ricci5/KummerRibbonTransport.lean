import Ricci5.KummerRibbonCurl

/-! # Split evolution written as a material derivative and the curvature of the phase lift -/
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

def vector (H : Sheet X) (u : Stroke) (x : X) (y : Space X) :=
  y.1 • curl H (u.value,x) u.slope u.speed + fderiv ℝ H.lift (u.value,x) (0,y.2) u.speed

def material (H : Sheet X) (u : Stroke) (x : X) (y z : Space X) :=
  fderiv ℝ H.metric (u.value,x) (flow H (u.value,x) u.speed) y.2 z.2 +
  H.metric (u.value,x) (vector H u x y) z.2 + H.metric (u.value,x) y.2 (vector H u x z)

theorem transport (m : H.Regular u.value x) (y : Space X) :
    Shift.transportRate (H.twist u x) (H.slope u x) y = up (vector H u x y) := by
  rw [Shift.transportRate,twist m]
  change up (y.1 • curl H (u.value,x) u.slope u.speed - H.slope u x (vertical y)) = _
  rw [rate m,sub_neg_eq_add]
  rfl

theorem material_eq (m : H.Regular u.value x) (y z : Space X) :
    Shift.evolution (H.back u x) (H.dt u x) (H.twist u x) (H.advect u x)
      (H.slope u x) y z = material H u x y z := by
  rw [Shift.evolution,time_block m,transport m,transport m,Sheet.back_val]
  simp [Sheet.product,block_apply,up,q,v,material]

end Ricci5.Ribbon
