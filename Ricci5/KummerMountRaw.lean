import Ricci5.KummerMountShear

/-! # The two-jet of the coordinate tensor, including both derivative slots -/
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

theorem spatial_coat (b : ContDiffAt ℝ 2 B p) (g : ContDiffAt ℝ 2 G p) :
    spatial (coat B G) p = (Foliation.drift B p).coord (spatial G p) := by
  have c := smooth b g
  apply jet_ext
  · intro y z; rfl
  · intro x y z
    exact first (b.differentiableAt (by norm_num)) (g.differentiableAt (by norm_num))
      (c.differentiableAt (by norm_num)) x y z
  intro t x y z
  have b₁ : ContDiffAt ℝ 1 (fderiv ℝ B) p := b.fderiv_right (by norm_num)
  have g₁ : ContDiffAt ℝ 1 (fderiv ℝ G) p := g.fderiv_right (by norm_num)
  have c₁ : ContDiffAt ℝ 1 (fderiv ℝ (coat B G)) p := c.fderiv_right (by norm_num)
  have j := line (b₁.differentiableAt one_ne_zero) t
  have u := line (c₁.differentiableAt one_ne_zero) t
  have v := line (g₁.differentiableAt one_ne_zero) t
  have w := line (g.differentiableAt (by norm_num)) t
  have k := sheared (b.differentiableAt (by norm_num)) t
  have h₁ := ((evald v x).clm_apply (k y)).clm_apply (k z)
  have h₂ := (w.clm_apply (lift (evald j x) y)).clm_apply (k z)
  have h₃ := (w.clm_apply (k y)).clm_apply (lift (evald j x) z)
  have res := (evald (evald (evald u x) y) z).unique
    (((h₁.add h₂).add h₃).congr_of_eventuallyEq (by
      filter_upwards [(ray_tendsto p t).eventually (g.eventually (by simp)),
        (ray_tendsto p t).eventually (b.eventually (by simp)),
        (ray_tendsto p t).eventually (c.eventually (by simp))] with r hg hb hc
      exact first (hb.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
        (hc.differentiableAt (by norm_num)) x y z))
  simp only [ray_zero,add_apply] at res
  simp only [Shift.coord,LinearJet.act_dd,Shift.raw_A,Shift.raw_B,Shift.raw_C]
  simp only [Foliation.drift,Shift.β,Shift.d,Shift.dd,Jet.dd,Jet.d,Jet.val,spatial]
  rw [res]
  ring

variable {φ : Space X → Space X} {R : Space X → Form (Space X)} {D : Space X → X}

theorem pull_coat (b : ContDiffAt ℝ 2 B p) (g : ContDiffAt ℝ 2 G p)
    (d : ContDiffAt ℝ 2 D (φ p)) (r : ContDiffAt ℝ 2 R (φ p))
    (k : Pullback φ (coat D R) (coat B G) p)
    (c : ContDiffAt ℝ 3 φ p) (J : Space X ≃L[ℝ] Space X)
    (hj : J.toContinuousLinearMap = fderiv ℝ φ p) :
    (change c J hj).Pulls ((Foliation.drift D (φ p)).coord (spatial R (φ p)))
      ((Foliation.drift B p).coord (spatial G p)) := by
  rw [←spatial_coat b g,←spatial_coat d r]
  exact k.spatial c (smooth d r) (smooth b g) _ hj

end Ricci5.Mount
