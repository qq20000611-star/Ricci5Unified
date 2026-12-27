import Ricci5.KummerMeridianTemporal

/-! # Exact identification of all five-dimensional reference components -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meridian

open Kummer Kummer.Residual Kummer.PeriodFrame
open ALE (Spin)
open EguchiHanson
open Pencil
variable {u : Stroke} {b t : ℝ} {x y z : Space4} {ξ : Spin}
    {ι : Type*} [Fintype ι] {i j : Fin 4} {A T : ℝ → Spin}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

variable (h : Mark.Band u.value) (m : x ∈ chart 0)
include h m

theorem motion (w : Space4) :
    Shift.transportRate w (radial.slope u x) =
      Shift.transportRate w (Foliation.timeD (size u) (yaw u) x) := by
  apply ContinuousLinearMap.ext
  intro y
  change up (q y • w - radial.slope u x (up (v y))) = _
  rw [generator h m]
  rfl

theorem reference (a : Frame Space4 ι) (y z : Space Space4) :
    (radial.input u x).free a.axial y z =
      Foliation.reference a (area u) (spin u) (change u) (yaw u)
        (radial.twist u x) (0,x) y z := by
  change (radial.shear u x).operator a.axial 1 (radial.back u x) (radial.input u x).ref
    (radial.back u x) (radial.input u x).ref (radial.dt u x) (radial.twist u x)
    (radial.advect u x) (radial.slope u x) 0 0 y z = _
  have l : Shift.axisD 0 = (0 : Lin (Space Space4) (Space Space4)) := by
    apply ContinuousLinearMap.ext; intro p; simp [Shift.axisD]
  simp only [Foliation.reference,Shift.reference,zero_smul,l,Shift.operator,Shift.evolution,
    motion h m,sharp h m a,at_origin,time h m,advect,drift,back]

theorem mixed (a : Frame Space4 ι) (y : Space4) :
    (radial.input u x).free a.axial axis (up y) =
      Spatial.raw (size u) x (radial.twist u x) y := by
  rw [reference h m,Foliation.Good.mixed (aligned h m)]
  simp only [Foliation.base,at_origin]

theorem tangent (a : Frame Space4 ι) (i j : Fin 4) :
    (radial.input u x).free a.axial (up (Spatial.unit i)) (up (Spatial.unit j)) =
      (ALE.TT (size u) (ALE.velocity (size u) (change u) (yaw u)) x -
        ALE.axial (area u) (spin u) 0 x) i j := by
  rw [reference h m]
  have g := (aligned h m).force_eq a (change u) (yaw u) (radial.twist u)
  simp only [at_origin] at g
  exact congrArg (fun G => G i j) g

end Ricci5.Meridian
