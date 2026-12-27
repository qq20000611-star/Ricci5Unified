import Ricci5.KummerMountCommute

/-! # Additive two-jets and pullback after adjoining a correction -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Mount

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {p : Space X} {t r : ℝ} {u : Stroke} {b : Spin} {H K : Sheet X}
    {ι : Type*} [Fintype ι] {a : Frame (Space X) ι}
    {h g : Jet (Space X)} {y z : Space X}
variable {σ : ℝ} {ψ : X → X} {U V : Space X → Form (Space X)}

omit [FiniteDimensional ℝ X] in
theorem spatial_add (m : ContDiffAt ℝ 2 U p) (n : ContDiffAt ℝ 2 V p) :
    spatial (U+V) p = spatial U p + spatial V p := by
  have h : fderiv ℝ (U+V) =ᶠ[𝓝 p] (fderiv ℝ U + fderiv ℝ V) := by
    filter_upwards [m.eventually (by simp),n.eventually (by simp)] with y a b
    exact fderiv_add (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num))
  have a : ContDiffAt ℝ 1 (fderiv ℝ U) p := m.fderiv_right (by norm_num)
  have b : ContDiffAt ℝ 1 (fderiv ℝ V) p := n.fderiv_right (by norm_num)
  refine Prod.ext rfl (Prod.ext h.eq_of_nhds ?_)
  exact h.fderiv_eq.trans (fderiv_add (a.differentiableAt one_ne_zero)
    (b.differentiableAt one_ne_zero))

theorem ambient_reg (m : H.Regular u.value x) :
    ContDiffAt ℝ 2 (H.ambient u) (0,x) :=
  (Pencil.smooth (Sheet.smooth_product m)).of_le (by simp)

omit [FiniteDimensional ℝ X] in
theorem hor_reg (m : H.Regular u.value x) :
    ContDiffAt ℝ 2 (H.horizontal u) (0,x) :=
  (Sheet.regular_horizontal m).of_le (by simp)

end Ricci5.Mount
