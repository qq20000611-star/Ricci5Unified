import Ricci5.KummerPencilSound
import Ricci5.KummerB4Pullback
import Ricci5.KummerMarkComponents

/-! # Actual coordinate metrics and their first derivatives in a moving frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Mount

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {p : Space X} {t r s : ℝ} {u : Stroke} {b : Spin} {H K : Sheet X}
    {ι : Type*} [Fintype ι] {a : Frame (Space X) ι}
    {h g : Jet (Space X)} {y z : Space X}
variable {B : Space X → X} {G : Space X → Form (Space X)}
    {n : WithTop ℕ∞}

def coat (B : Space X → X) (G : Space X → Form (Space X)) (p : Space X) :
    Form (Space X) := slot2 y z => G p (shear (B p) y) (shear (B p) z)

theorem coat_apply (B : Space X → X) (G : Space X → Form (Space X)) (p y z : Space X) :
    coat B G p y z = G p (shear (B p) y) (shear (B p) z) := rfl

theorem smooth (b : ContDiffAt ℝ n B p) (g : ContDiffAt ℝ n G p) :
    ContDiffAt ℝ n (coat B G) p := by
  apply Mark.linear_smooth
  intro y
  apply Mark.linear_smooth
  intro z
  simp only [coat_apply,shear_apply]
  fun_prop

omit [FiniteDimensional ℝ X] in
theorem lift {f : ℝ → X} {d : X} (h : HasDerivAt f d 0) (y : Space X) :
    HasDerivAt (fun r => q y • up (f r)) (q y • up d) 0 :=
  (up.hasFDerivAt.comp_hasDerivAt 0 h).const_smul (q y)

omit [FiniteDimensional ℝ X] in
theorem sheared (b : DifferentiableAt ℝ B p) (x y : Space X) :
    HasDerivAt (fun r => shear (B (ray p x r)) y)
      (q y • up (fderiv ℝ B p x)) 0 := (lift (line b x) y).const_add _

theorem first (b : DifferentiableAt ℝ B p) (g : DifferentiableAt ℝ G p)
    (c : DifferentiableAt ℝ (coat B G) p) (x y z : Space X) :
    fderiv ℝ (coat B G) p x y z =
      fderiv ℝ G p x (shear (B p) y) (shear (B p) z) +
      G p (q y • up (fderiv ℝ B p x)) (shear (B p) z) +
      G p (shear (B p) y) (q z • up (fderiv ℝ B p x)) := by
  have k := (evald (evald (line c x) y) z).unique
    (((line g x).clm_apply (sheared b x y)).clm_apply (sheared b x z))
  simpa only [ray_zero,add_apply] using k

end Ricci5.Mount
