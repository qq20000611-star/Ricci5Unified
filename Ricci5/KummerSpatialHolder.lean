import Ricci5.KummerSpatialIncrement
import Ricci5.ChartDifferenceQuotient

/-! Control of spatial differences on two nested balls, for both the
coefficient rows and the nonhomogeneous right hand side. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Spatial
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {o v : X} {R s α C t : ℝ}

structure DerivativeBound (f : X → Y) (o : X) (R α C : ℝ) : Prop where
  nonneg : 0 ≤ C
  diff : ∀ x ∈ closedBall o R, DifferentiableAt ℝ f x
  sup : ∀ x ∈ closedBall o R, ‖fderiv ℝ f x‖ ≤ C
  osc : ∀ x ∈ closedBall o R, ∀ y ∈ closedBall o R,
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ α

theorem shifted_mem (hv : ‖v‖ ≤ 1) (ht : |t| ≤ R - s)
    {x : X} (hx : x ∈ closedBall o s) : x + t • v ∈ closedBall o R := by
  have b : ‖t • v‖ ≤ R - s := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans ht
  apply mem_closedBall.mpr
  have h := dist_triangle (x+t • v) x o
  rw [dist_eq_norm (x+t • v) x,add_sub_cancel_left] at h
  linarith [mem_closedBall.mp hx]

theorem inc_bound {f : X → Y} (df : ∀ x ∈ closedBall o R, DifferentiableAt ℝ f x)
    (sup : ∀ x ∈ closedBall o R, ‖fderiv ℝ f x‖ ≤ C) (hn : 0 ≤ C)
    (hv : ‖v‖ ≤ 1) (ht : |t| ≤ R - s) (ne : t ≠ 0) {x : X} (hx : x ∈ closedBall o s) :
    ‖inc f v t x‖ ≤ C := by
  have sub : s ≤ R := by linarith [abs_nonneg t]
  have b := (convex_closedBall o R).norm_image_sub_le_of_norm_fderiv_le df sup
    (closedBall_subset_closedBall sub hx) (shifted_mem hv ht hx)
  rw [add_sub_cancel_left,norm_smul] at b
  rw [inc,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ne)]
  exact b.trans ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg t) hv)
    hn).trans_eq (mul_comm _ _))

theorem DerivativeBound.increment {f : X → Y} (b : DerivativeBound f o R α C)
    (hv : ‖v‖ ≤ 1) (ht : |t| ≤ R - s) (ne : t ≠ 0) :
    (∀ x ∈ closedBall o s, ‖inc f v t x‖ ≤ C) ∧
    ∀ x ∈ closedBall o s, ∀ y ∈ closedBall o s,
      ‖inc f v t x - inc f v t y‖ ≤ C * dist x y ^ α := by
  refine ⟨fun _ hx => inc_bound b.diff b.sup b.nonneg hv ht ne hx, ?_⟩
  intro x hx y hy
  have sub : s ≤ R := by linarith [abs_nonneg t]
  have h := Ricci5.Analysis.quotient_oscillation (convex_closedBall o R) b.diff b.osc
    x y v ne (closedBall_subset_closedBall sub hx) (closedBall_subset_closedBall sub hy)
    (shifted_mem hv ht hx) (shifted_mem hv ht hy)
  exact h.trans (mul_le_of_le_one_right (mul_nonneg b.nonneg (Real.rpow_nonneg dist_nonneg _)) hv)

theorem inc_steps {r : ℝ} (h : r < R) :
    ∃ N : ℕ, ∀ n : ℕ, |((↑(n+N) : ℝ)⁻¹)| ≤ R-r ∧ (↑(n+N) : ℝ)⁻¹ ≠ 0 := by
  have cv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ev := (cv.eventually (gt_mem_nhds (sub_pos.mpr h))).and (eventually_gt_atTop 0)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  refine ⟨N,fun n => ?_⟩
  obtain ⟨le,pos⟩ := hN (n+N) (Nat.le_add_left _ _)
  have hp : 0 < (↑(n+N) : ℝ)⁻¹ := by positivity
  exact ⟨by rw [abs_of_pos hp]; exact le.le, hp.ne'⟩

end Ricci5.Kummer.Spatial
