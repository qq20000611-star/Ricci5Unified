import Ricci5.KummerMeridianRadial

/-! # Identifying spatial jets with the exact Eguchi–Hanson foliation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meridian

open Kummer Kummer.Residual Kummer.PeriodFrame
open ALE (Spin)
open EguchiHanson
open Pencil
variable {u : Stroke} {b m t : ℝ} {x y z : Space4} {ξ : Spin}
    {ι : Type*} [Fintype ι] {i j : Fin 4} {A T : ℝ → Spin}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

theorem at_origin (u : Stroke) : area u 0 = size u := by
  simp [area,ALE.area,size]

theorem aligned (h : Mark.Band u.value) (m : x ∈ chart 0) :
    Foliation.Good (area u) (spin u) (0,x) := by
  have k : ContDiff ℝ ∞ u.curve := by unfold Stroke.curve; fun_prop
  have l : ContDiff ℝ ∞ u.tangent := by unfold Stroke.tangent; fun_prop
  have d : Mark.Band (u.curve 0) := by simpa
  exact ⟨d.pos,((ALE.regular.area (v:=u.curve 0) d.1).comp 0 k.contDiffAt).of_le (by simp),
    (Mark.spin_smooth d k.contDiffAt l.contDiffAt).of_le (by simp),m⟩

theorem back (u : Stroke) (x : Space4) :
    radial.back u x = Foliation.bundleJet (Foliation.base (area u)) (0,x) := rfl

theorem horizontal (u : Stroke) :
    radial.horizontal u = Foliation.motion (area u) (spin u) := by
  funext z
  simp only [Sheet.horizontal,along,lift,neg_neg]
  rfl

theorem drift (u : Stroke) (x : Space4) :
    radial.shear u x = Foliation.drift (Foliation.motion (area u) (spin u)) (0,x) := by
  rw [Sheet.shear,horizontal]

theorem advect (u : Stroke) (x : Space4) :
    radial.advect u x = ALE.beta (size u) (yaw u) x := by
  rw [Sheet.advect_val,lift,neg_neg]; rfl

theorem sharp (h : Mark.Band u.value) (m : x ∈ chart 0) (a : Frame Space4 ι) :
    (radial.input u x).ref = sharpBlock 1 (Foliation.inverse (area u) (0,x)) := by
  have k := (aligned h m).splitting a
  have r := k.normal.metric k.metric k.lapse
  exact DualAt.inverse (A:=(radial.back u x).val) ⟨r.left,r.right⟩

end Ricci5.Meridian
