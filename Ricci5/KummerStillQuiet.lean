import Ricci5.KummerStillStatic

/-! # The two reference cancellations needed for second-order axial gain -/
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

structure Quiet (H : Sheet X) (a : Frame (Space X) ι) (b : Spin) (x : X) : Prop where
  static : ∀ y z, (H.input (stop b) x).free a y z = 0
  mixed : ∀ u : Stroke, u.value = b → u.speed = 0 →
    ∀ y, (H.input u x).free a axis (up y) = 0

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ W] in
theorem axis_eq (ψ : Spin × X → W) (b : Spin) (x : X) :
    Ribbon.ferry ψ (b,x) (Kummer.Residual.axis : Space X) = Kummer.Residual.axis := by
  simp [Ribbon.ferry,Ribbon.push,Kummer.Residual.axis,Prod.mk_zero_zero]

theorem Quiet.pull (n : Quiet G d b (ψ (b,x)))
    (r : Ribbon.Covers H G ψ (b,x)) (h : H.Sound b x) (m : G.Sound b (ψ (b,x)))
    (A : X ≃L[ℝ] W) (a : Frame (Space X) ι) : Quiet H a b x := by
  constructor
  · intro y z
    have u := Ribbon.Covers.free (u:=stop b) r h m A a d y z
    exact u.trans (n.static _ _)
  intro u j k y
  subst b
  rw [r.free h m A a d,axis_eq]
  exact n.mixed u rfl k _

theorem Quiet.descend (h : Quiet H a b x)
    (r : Ribbon.Covers H G ψ (b,x)) (m : H.Sound b x) (n : G.Sound b (ψ (b,x)))
    (A : X ≃L[ℝ] W) (d : Frame (Space W) κ)
    (k : Function.Surjective (Ribbon.push ψ (b,x))) : Quiet G d b (ψ (b,x)) := by
  constructor
  · rintro ⟨s,y⟩ ⟨t,z⟩
    obtain ⟨y,rfl⟩ := k y
    obtain ⟨z,rfl⟩ := k z
    exact (Ribbon.Covers.free (u:=stop b) r m n A a d (s,y) (t,z)).symm.trans (h.static _ _)
  intro u j l y
  subst b
  obtain ⟨y,rfl⟩ := k y
  have g := r.free m n A a d axis (up y)
  rw [axis_eq] at g
  exact g.symm.trans (h.mixed _ rfl l _)

end Ricci5.Still
