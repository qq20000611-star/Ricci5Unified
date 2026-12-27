import Ricci5.KummerFluxAlgebra

/-! # Discarding the time jet without changing spatial curvature -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.CanonicalForm Kummer.Residual
open Kummer.AxisHeat (Ix)
open Canvas (Room frame)
open Pencil (Sheet Stroke Input Positive)
variable {G H : Input C2} {g h : Jet Room} {b : Sharp Room} {s r : ℝ}
    {u w : Stroke} {K : Sheet C2} {p : C2} {x y : Room}

def silent (u : Stroke) : Stroke := (u.value,u.slope,u.bend,0)

theorem silent_smooth : ContDiff ℝ ∞ silent := by
  unfold silent Stroke.value Stroke.slope Stroke.bend
  fun_prop

@[simp] theorem silent_dilate (u : Stroke) (r : ℝ) :
    (silent u).dilate r = silent (u.dilate r) := by
  simp [silent,Stroke.dilate,Stroke.value,Stroke.slope,Stroke.bend,Stroke.speed]

def part (G : Input C2) (h : Jet Room) (x y : Room) :=
  ricci frame (G.shift.split (G.base+h)) (G.inv h) x y

def Dormant (G : Input C2) := ∀ x y, G.free frame x y = 2 * part G 0 x y

theorem dormant (K : Sheet C2) (u : Stroke) (p : C2) (s : u.speed = 0) :
    Dormant (K.input u p) := by
  intro x y
  rw [part,Input.inv,add_zero]
  exact Still.free_zero_speed s K p frame x y

theorem quiet (K : Sheet C2) (u : Stroke) (p : C2) :
    Dormant (K.input (silent u) p) := dormant K _ _ rfl

theorem omit_time (K : Sheet C2) (u : Stroke) (p : C2) (h : Jet Room) :
    energy (K.input (silent u) p) h = energy (K.input u p) h :=
  replace rfl rfl h

end Ricci5.Flux
