import Ricci5.KummerCapWriteSmooth

/-! # Joint regularity of all three truncated insertions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

variable [FlatShape]

open Kummer.PeriodFrame
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {A : X → C2} {B : X → ℝ} {F G : X → Spin}

theorem smooth_modes (h : 0 < B x) (b : ContDiffAt ℝ ∞ B x) (g : ContDiffAt ℝ ∞ G x)
    (k : ContDiffAt ℝ ∞ A x) (d : Bool) :
    ContDiffAt ℝ ∞ (fun z => modes d (B z) (G z) (A z)) x := by
  have l (i) := (contDiff_apply ℝ ℝ i).contDiffAt.comp x g
  have m : ContDiffAt ℝ ∞ (fun z => mixed d (G z) (A z)) x := by
    apply Mark.form_smooth (fun _ => mixed_symm _ _ _)
    intro j
    simp_rw [mixed_diag]
    have y := (ALE.angular_smooth d).contDiffAt.comp x (k.prodMk (contDiffAt_const (c:=j)))
    exact ((l 0).mul (Complex.imCLM.contDiff.contDiffAt.comp x y)).add
      ((l 1).mul (Complex.reCLM.contDiff.contDiffAt.comp x y))
  have f : ContDiff ℝ ∞ fibreSquare := by unfold fibreSquare; fun_prop
  have r : ContDiffAt ℝ ∞ (fun z => variationRate (B z) (A z)) x :=
    b.div ((b.pow 2).add (f.contDiffAt.comp x k))
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (fibreSquare_nonneg _)).ne'
  exact r.smul (m.add ((l 2).smul (scale_smooth h b k)))

theorem smooth_put (h : Mark.Band (F x)) (f : ContDiffAt ℝ ∞ F x)
    (k : ContDiffAt ℝ ∞ A x) (u : Spin) (d : Bool) :
    ContDiffAt ℝ ∞ (fun z => put (F z) u d (A z)) x := by
  have r : ContDiffAt ℝ ∞ (fun z => radius (F z)) x := h.smooth.comp _ f
  have a : 0 < radius (F x) := h.scale_pos
  have m : ContDiffAt ℝ ∞ (fun z => momentum (radius (F z)^2) (A z)) x := by
    simp_rw [momentum,add_comm ((_ ^ 2) ^ 2)]
    exact ALE.scaleSq_smooth (sq_pos_of_pos a) (r.pow 2) k le_rfl
  have t := (m.sqrt (momentum_pos (sq_pos_of_pos a) _).ne').div
    ((contDiffAt_const (c:=(6:ℝ))).mul r) (by dsimp; positivity)
  have e : ContDiff ℝ ∞ Main.Setup.mask :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  exact (e.contDiffAt.comp x t).smul
    (smooth_modes (B:=fun z => radius (F z)^2) (G:=fun z => axes (F z) u) (sq_pos_of_pos a) (r.pow 2) ((axes_smooth h u).comp x f) k d)

end Ricci5.CapWrite
