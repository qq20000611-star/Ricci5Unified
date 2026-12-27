import Ricci5.KummerMeridianAxial

/-! # Time derivatives and angular generators on the Euler patch -/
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

theorem generator (y : Space4) :
    radial.slope u x (up y) = Foliation.timeD (size u) (yaw u) x (up y) := by
  have d := (sound h m).regular
  have e : Foliation.Good (fun _ => size u) (fun _ => yaw u) (0,x) :=
    ⟨h.pos,contDiffAt_const,contDiffAt_const,m⟩
  have a : Foliation.leaf (radial.generator u) 0 =
      Foliation.leaf (Foliation.timeShift (size u) (yaw u)) 0 := funext (advect u)
  rw [Sheet.slope,Foliation.timeD,←Foliation.along
    ((Sheet.regular_generator d).differentiableAt (by simp)),
    ←Foliation.along (F:=Foliation.timeShift (size u) (yaw u)) (e.spin.differentiableAt (by norm_num))]
  exact congrArg (fun f => fderiv ℝ f x y) a

theorem temporal :
    ticks radial.metric u x = Foliation.fibreTime (size u) (change u) x := by
  have a := ((ALE.regular.area (v:=u.value) h.1).differentiableAt (by simp))
  have d := line ((Foliation.time_line h.pos m (change u) (yaw u)).metric.differentiableAt
    (by norm_num)) axis
  have r : DifferentiableAt ℝ (fun t => Spatial.raw t x) (magnitude u.value) :=
    ((metric h.pos x).differentiableAt (by simp)).comp (magnitude u.value)
      (f:=fun t => (t,x)) (differentiableAt_id.prodMk (differentiableAt_const _))
  have e := r.hasFDerivAt
  have el := e
  conv at el => arg 3; rw [←ray_zero u.value u.speed]
  have l := el.comp_hasDerivAt 0 (line a u.speed)
  conv at e => arg 3; rw [←Foliation.line_zero (magnitude u.value) (change u)]
  have j := e.comp_hasDerivAt 0 (Foliation.line_has (magnitude u.value) (change u))
  have k := rate ((sound h m).regular.1.differentiableAt (by simp)) (u:=u)
  refine (k.unique l).trans ?_
  symm
  exact d.unique (j.congr_of_eventuallyEq (by
    filter_upwards with t
    simp [ray,axis,Foliation.base]))

theorem time :
    radial.dt u x = block 0 (Foliation.fibreTime (size u) (change u) x) := by
  rw [←temporal h m]
  apply ContinuousLinearMap.ext; intro y
  apply ContinuousLinearMap.ext; intro z
  rw [Sheet.dt,ticks,Ribbon.product_deriv (sound h m).regular,block_apply]
  simp only [zero_mul,zero_add]
  rfl

end Ricci5.Meridian
