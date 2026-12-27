import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! Recover a derivative in operator norm from pointwise derivatives
and continuity of the derivative in operator norm, by estimating the
Taylor remainder on an open ball before taking the supremum. -/
noncomputable section
open Set Metric Filter Topology Asymptotics
namespace Ricci5.Kummer.RealGeometry
variable {W X Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → W →L[ℝ] Y} {g : X → W →L[ℝ] X →L[ℝ] Y} {S : Set X}

theorem hasFDerivAt_reading {x : X}
    (df : ∀ᶠ z in 𝓝 x, ∀ w, HasFDerivAt (fun t => f t w) (g z w) z)
    (dg : ContinuousAt g x) : HasFDerivAt f (g x).flip x := by
  rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε he
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp
    (df.and (dg.eventually (ball_mem_nhds (g x) he)))
  filter_upwards [ball_mem_nhds x hr] with y hy
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg he.le (norm_nonneg _))
  intro w hw
  have h (z) (hz : z ∈ ball x r) : ‖g z w - g x w‖ ≤ ε := by
    have b : ‖g z - g x‖ < ε := lt_of_eq_of_lt (dist_eq_norm (g z) (g x)).symm (mem_ball.mp (inc hz).2)
    simpa only [sub_apply,hw,mul_one] using
      ((g z - g x).le_opNorm w).trans (mul_le_mul_of_nonneg_right b.le (norm_nonneg w))
  exact (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => ((inc hz).1 w).hasFDerivWithinAt) h (mem_ball_self hr) hy

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem contDiffOn_reading_succ {n : ℕ} (hs : IsOpen S)
    (df : ∀ z ∈ S, ∀ w, HasFDerivAt (fun t => f t w) (g z w) z)
    (dg : ContDiffOn ℝ n g S) : ContDiffOn ℝ (n + 1 : ℕ) f S := by
  have der (x) (hx : x ∈ S) : HasFDerivAt f (g x).flip x :=
    hasFDerivAt_reading (eventually_of_mem (hs.mem_nhds hx) df)
      (dg.continuousOn.continuousAt (hs.mem_nhds hx))
  rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_fderiv_of_isOpen hs]
  refine ⟨fun x hx => (der x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  let H : (W →L[ℝ] X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] W →L[ℝ] Y) :=
    (ContinuousLinearMap.flipₗᵢ ℝ W X Y).toContinuousLinearEquiv.toContinuousLinearMap
  have hc : ContDiff ℝ n H := by exact ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=W →L[ℝ] X →L[ℝ] Y) (F:=X →L[ℝ] W →L[ℝ] Y) (n:=n) H
  have flip : ContDiffOn ℝ n (H ∘ g) S := hc.comp_contDiffOn dg
  exact flip.congr (fun x hx => (der x hx).fderiv)

end Ricci5.Kummer.RealGeometry
