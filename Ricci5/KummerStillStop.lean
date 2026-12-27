import Ricci5.KummerRibbonFree
import Ricci5.KummerPencilSmooth
import Ricci5.KummerPencilMirror

/-! # Vanishing of the transport and the linear correction at a constant period -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Still

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {p : Space X} {t r : ℝ} {u : Stroke} {b : Spin} {H K : Sheet X}
    {ι : Type*} [Fintype ι] {a : Frame (Space X) ι}
    {h g : Jet (Space X)} {y z : Space X}

def stop (b : Spin) : Stroke := (b,0,0,0)

@[simp] theorem dilate_zero (u : Stroke) : u.dilate 0 = stop u.value := by
  simp [Stroke.dilate,stop]

@[simp] theorem curve (b : Spin) (r : ℝ) : (stop b).curve r = b := by
  change b + r • (0:Spin) + (r^2/2) • (0:Spin) = b
  simp

@[simp] theorem tangent (b : Spin) (r : ℝ) : (stop b).tangent r = 0 := by
  change (0:Spin) + r • (0:Spin) = 0
  simp

variable (H : Sheet X) (b : Spin) (x : X)

omit [FiniteDimensional ℝ X] in
theorem shear : H.shear (stop b) x = 0 := by
  have q : H.horizontal (stop b) = fun _ => 0 := by funext; simp [Sheet.horizontal]
  rw [Sheet.shear,q,Foliation.drift]
  simp

omit [FiniteDimensional ℝ X] in
theorem silent {u : Stroke} (h : u.speed = 0) :
    H.advect u x = 0 ∧ H.slope u x = 0 ∧ H.twist u x = 0 := by
  have g : H.generator u = fun _ => 0 := by funext; simp [Sheet.generator,h]
  have l : H.slope u x = 0 := by simp [Sheet.slope,g]
  have k : H.advect u x = 0 := by simp [Sheet.advect,g]
  exact ⟨k,l,by simp [Sheet.twist,Shift.twist,l,k,Sheet.mixed,ticks,h,Prod.mk_zero_zero]⟩

theorem moving :
    (H.input (stop b) x).moving = (H.input (stop b) x).rest := by
  have h := silent H x (u:=stop b) rfl
  simp only [Input.moving,Input.rest,Input.shift,Input.motion,Input.slope,
    Input.twist,Input.fixed,Sheet.input, h.1,h.2.1,h.2.2,shear]
  rfl

theorem linear (a : Frame (Space X) ι) (h : Jet (Space X)) (y z : Space X) :
    (H.input (stop b) x).linear a h y z = 0 := by
  rw [Input.linear,moving,sub_self]

end Ricci5.Still
