import Ricci5.KummerFoliationDrift

/-! # The second material derivative and the derivative of the transverse second fundamental form -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {H P : Space X → Form X} {W : Space X → X} {p : Space X} {x y z : X}
  {A : Space X → Sharp X} {I : Type*} [Fintype I] {f : Frame X I}

variable (d : ContDiffAt ℝ 2 H p) (k : ContDiffAt ℝ 2 W p)
include d k

theorem move_smooth : ContDiffAt ℝ 1 (move H W) p := by
  have a : ContDiffAt ℝ 1 (fderiv ℝ H) p := d.fderiv_right (by norm_num)
  have b : ContDiffAt ℝ 1 (fderiv ℝ W) p := k.fderiv_right (by norm_num)
  have u : ContDiffAt ℝ 1 H p := d.of_le (by norm_num)
  have z : ContDiffAt ℝ 1 W p := k.of_le (by norm_num)
  apply Mark.linear_smooth
  intro v
  apply Mark.linear_smooth
  intro y
  have e := (d.eventually (by simp)).mono fun _ h => formula (h.differentiableAt (by norm_num)) W v y
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  fun_prop

theorem material_d (v : Space X) (x y : X) :
    fderiv ℝ (move H W) p v x y = (drift W p).flowD (bundleJet H p) v x y :=
  (evald (evald (line ((move_smooth d k).differentiableAt one_ne_zero) v) x) y).unique
    (rate d k _ x y)

theorem acceleration (x y : X) :
    (drift W p).acceleration (bundleJet H p) x y = move (move H W) W p x y := by
  rw [formula ((move_smooth d k).differentiableAt one_ne_zero),Shift.acceleration,
    ←material_d d k,Shift.n,map_sub,sub_apply,sub_apply,move_apply,move_apply]
  rfl

theorem divergence (f : Frame X I) (b : Sharp X) (z : X) :
    (drift W p).divergence (bundleJet H p) b f z =
    ∑ i, grad (lc (leaf H p.1) (fun _ => b) p.2) (spatial (leaf (move H W) p.1) p.2)
      (b (f.l i)) (f.e i) z := by
  apply Finset.sum_congr rfl
  intro i _
  rw [grad_apply,←material_d d k,restrict d]
  simp only [lc,spatial,Jet.val,Jet.d,along ((move_smooth d k).differentiableAt one_ne_zero)]
  rw [show leaf (move H W) p.1 p.2 = move H W p from rfl,move_apply,move_apply]

end Ricci5.Foliation
