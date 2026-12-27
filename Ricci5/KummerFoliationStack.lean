import Ricci5.KummerFoliationMetric

/-! # Second derivatives of the block metric and unit axial lapse -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {H P : Space X → Form X} {W : Space X → X} {p : Space X} {x y z : X}
  {A : Space X → Sharp X} {I : Type*} [Fintype I] {f : Frame X I}

theorem stack_second (m : ContDiffAt ℝ 2 H p) (u w : Space X) :
    (bundleJet H p).dd u w = embed (fderiv ℝ (fderiv ℝ H) p u w) := by
  have a : ContDiffAt ℝ 1 (fderiv ℝ (stack H)) p :=
    (stack_smooth m).fderiv_right (by norm_num)
  have b : ContDiffAt ℝ 1 (fderiv ℝ H) p := m.fderiv_right (by norm_num)
  have e := evald (line (a.differentiableAt one_ne_zero) u) w
  have g := embed.hasFDerivAt.comp_hasDerivAt 0 (evald (line (b.differentiableAt one_ne_zero) u) w)
  refine (e.congr_of_eventuallyEq ?_).unique g
  filter_upwards [(ray_tendsto p u).eventually (m.eventually (by simp))] with s h
  exact (stack_deriv (h.differentiableAt (by norm_num)) w).symm

theorem orthogonal (d : ContDiffAt ℝ 2 H p) (s : ∀ᶠ q in 𝓝 p, Mark.Symm (H q)) :
    (bundleJet H p).Orthogonal 1 := by
  constructor
  · apply spatial_sym (stack_smooth d)
    filter_upwards [s] with y h x z
    simp only [stack,block_apply,h (v x) (v z)]
    ring
  · intro x; change block 1 (H p) axis x = _
    simp [block_apply]
  · intro t x; rw [stack_deriv (d.differentiableAt (by norm_num)),embed_apply]; simp
  · intro t u x; rw [stack_second d,embed_apply]; simp

theorem vertical (H : Space X → Form X) (p : Space X) (x y : X) :
    (bundleJet H p).val (up x) (up y) = H p x y := by
  change block 1 (H p) (up x) (up y) = _
  simp [block_apply]

theorem vertical_d (d : DifferentiableAt ℝ H p) (w : Space X) (x y : X) :
    (bundleJet H p).d w (up x) (up y) = fderiv ℝ H p w x y := by
  rw [stack_deriv d,embed_apply,v_up,v_up]

end Ricci5.Foliation
