import Ricci5.KummerOsculateSheet

/-! # Pullback of the true perturbed two-jet through an ordinary twice differentiable isometry -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Osculate

open Kummer.Residual (Space q Lin Jet Form Frame Pullback Change Shift)
open ALE (Spin)
open Pencil (Sheet Stroke Positive)
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : Space X} {x : X} {h : ℝ → Stroke}
    {H : Sheet X} {u : Stroke} {f : Spin × X → W}

namespace Curve
variable (d : Curve h)
include d

variable [FiniteDimensional ℝ X] {I : Type*} [Fintype I]
    {F : Space X → Space X} {g U : Space X → Form (Space X)}

theorem transfer (a : Frame (Space X) I)
    (J : Space X ≃L[ℝ] Space X) (j : J.toContinuousLinearMap = fderiv ℝ F (0,x))
    (k : H.Regular (h 0).value x)
    (u : ContDiffAt ℝ 2 F (0,x)) (v : ContDiffAt ℝ 2 g (F (0,x)))
    (s : ∀ᶠ t in 𝓝 (0,x), ∀ y z, g (F t) y z = g (F t) z y)
    (w : ContDiffAt ℝ 2 U (0,x))
    (n : Positive ((H.shear (h 0) x).coord (H.back (h 0) x + Kummer.Residual.spatial U (0,x))).val)
    (e : Pullback F g (Mount.coat (actual H h) (moving H h + U)) (0,x)) :
    ∃ c : Change (Space X), c.J = J ∧ c.Pulls (Kummer.Residual.spatial g (F (0,x)))
      ((H.shear (h 0) x).coord (H.back (h 0) x + Kummer.Residual.spatial U (0,x))) := by
  have l := d.base k
  have t := d.shift k
  have b : Kummer.Residual.spatial (moving H h + U) (0,x) =
      H.back (h 0) x + Kummer.Residual.spatial U (0,x) := by
    rw [Mount.spatial_add l.left w,l.spatial_eq]
    rfl
  have z : Foliation.drift (model H h) (0,x) = H.shear (h 0) x := t.drift_eq
  have r₀ : ContDiffAt ℝ 2 (moving H h + U) (0,x) := l.left.add w
  have r : Positive (Mount.coat (model H h) (moving H h + U) (0,x)) := by
    change Positive (Kummer.Residual.spatial (Mount.coat (model H h) (moving H h + U)) (0,x)).val
    rw [Mount.spatial_coat t.left r₀,z,b]
    exact n
  have m := (d.correction (d.generator k).left).isometry a J j u v s r₀ t.left r
    (correct H h) e
  rw [z,b] at m
  exact m

end Curve

end Ricci5.Osculate
