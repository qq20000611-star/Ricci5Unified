import Ricci5.KummerStillReflect

/-! # The spatial part of the residual is even along phase-jet dilation -/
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
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {G : Sheet W} {κ : Type*} [Fintype κ] {d : Frame (Space W) κ} {ψ : Spin × X → W}

omit [FiniteDimensional ℝ X] in
theorem parity (g : Form (Space X))
    (l : ∀ y, g axis (up y) = 0) (d : ∀ y, g (up y) axis = 0)
    (y z : Space X) : g (reflect X y) (reflect X z) = g y z := by
  have r (w : Space X) : reflect X w = (-w.1) • axis + up w.2 := by
    apply Prod.ext <;> simp [reflect,axis,up]
  have q (w : Space X) : w.1 • axis + up w.2 = w := by
    apply Prod.ext <;> simp [axis,up]
  rw [r,r]
  conv => rhs; rw [←q y,←q z]
  simp [map_add,add_apply,map_smul,smul_apply,l,d]
  ring

def freeze (u : Stroke) : Stroke := (u.value,u.slope,u.bend,0)

omit [FiniteDimensional ℝ X] in
theorem negative (u : Stroke) (r : ℝ) :
    u.dilate (-r) = Mount.turn (-1) (u.dilate r) := by
  simp [Mount.turn,Stroke.value,Stroke.slope,Stroke.bend,Stroke.speed,Stroke.dilate]

theorem even (m : H.Sound u.value x) (h : Quiet H a u.value x) (r : ℝ) (y z : Space X) :
    (H.input ((freeze u).dilate r) x).free a y z =
    (H.input ((freeze u).dilate (-r)) x).free a y z := by
  let w := (freeze u).dilate r
  have q : w.speed = 0 := smul_zero _
  have j : ∀ y, (H.input w x).flow a 0 axis (up y) = 0 :=
    fun y => (base_eq _ _ _ _).symm.trans (h.mixed w rfl q y)
  rw [negative,reflected (u:=w) m,base_eq,base_eq]
  exact (parity _ j (fun y => (Input.flow_sym (Ribbon.good (u:=w) m) a _ _).trans (j y)) y z).symm

end Ricci5.Still
