import Ricci5.KummerPencilRead

/-! # A transverse metric with its phase connection evaluated in five dimensions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}

structure Sheet (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  metric : Spin × X → Form X
  lift : Spin × X → Spin →L[ℝ] X

namespace Sheet
variable [FiniteDimensional ℝ X] (H : Sheet X)

def Regular (b : Spin) (x : X) := ContDiffAt ℝ ∞ H.metric (b,x) ∧ ContDiffAt ℝ ∞ H.lift (b,x)
def product (p : Spin × X) := block 1 (H.metric p)
def ambient (u : Stroke) := along H.product u
def horizontal (u : Stroke) (p : Space X) := -along H.lift u p (u.tangent p.1)
def generator (u : Stroke) (p : Space X) := -along H.lift u p u.speed
def dt (u : Stroke) (x : X) := ticks H.product u x
def mixed (u : Stroke) (x : X) := -ticks H.lift u x u.slope

def back (u : Stroke) (x : X) := spatial (H.ambient u) (0,x)
def lock (u : Stroke) (x : X) := H.back u.still x
def shear (u : Stroke) (x : X) := Foliation.drift (H.horizontal u) (0,x)
def advect (u : Stroke) (x : X) := H.generator u (0,x)
def slope (u : Stroke) (x : X) := fderiv ℝ (H.generator u) (0,x)
def twist (u : Stroke) (x : X) :=
  (H.shear u x).twist (H.mixed u x) (H.advect u x) (H.slope u x)

theorem back_val (u : Stroke) (x : X) : (H.back u x).val = H.product (u.value,x) :=
  centre H.product u x

theorem lock_val (u : Stroke) (x : X) : (H.lock u x).val = (H.back u x).val := by
  rw [lock,H.back_val,H.back_val]
  rfl

omit [FiniteDimensional ℝ X] in
theorem shear_val (u : Stroke) (x : X) : (H.shear u x).β = -H.lift (u.value,x) u.slope := by
  simp only [shear,Foliation.drift,Shift.β,horizontal,along,Stroke.at_zero,Stroke.slope_zero]

omit [FiniteDimensional ℝ X] in
theorem advect_val (u : Stroke) (x : X) : H.advect u x = -H.lift (u.value,x) u.speed := by
  simp only [advect,generator,along,Stroke.at_zero]
end Sheet

end Ricci5.Pencil
