import Ricci5.KummerRelabelLinear

/-! # Differentiation twice along an affine subspace -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Relabel

open Kummer.Residual
variable {E F V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {p : V} {E₀ : V → E} {B : Lin V E}
  {T : Lin F G} {f : E → F} {g : V → G}

structure Slice (E₀ : V → E) (B : Lin V E) : Prop where
  continuous : Continuous E₀
  rays : ∀ p x r, E₀ (ray p x r) = ray (E₀ p) (B x) r

variable (s : Slice E₀ B)
include s

theorem once (m : DifferentiableAt ℝ f (E₀ p)) (n : DifferentiableAt ℝ g p)
    (e : g =ᶠ[𝓝 p] T ∘ f ∘ E₀) (v : V) :
    fderiv ℝ g p v = T (fderiv ℝ f (E₀ p) (B v)) := by
  refine (line n v).unique ((T.hasFDerivAt.comp_hasDerivAt 0 (line m (B v))).congr_of_eventuallyEq ?_)
  filter_upwards [(ray_tendsto p v).eventually e] with r h
  simp only [h,Function.comp_apply,s.rays]

theorem twice (m : ContDiffAt ℝ 2 f (E₀ p)) (n : ContDiffAt ℝ 2 g p)
    (e : g =ᶠ[𝓝 p] T ∘ f ∘ E₀) (w v : V) :
    fderiv ℝ (fderiv ℝ g) p w v = T (fderiv ℝ (fderiv ℝ f) (E₀ p) (B w) (B v)) := by
  have u : ContDiffAt ℝ 1 (fderiv ℝ f) (E₀ p) := m.fderiv_right (by norm_num)
  have t : ContDiffAt ℝ 1 (fderiv ℝ g) p := n.fderiv_right (by norm_num)
  have a := evald (line (t.differentiableAt one_ne_zero) w) v
  have b := evald (line (u.differentiableAt one_ne_zero) (B w)) (B v)
  refine a.unique ((T.hasFDerivAt.comp_hasDerivAt 0 b).congr_of_eventuallyEq ?_)
  have h := ray_tendsto p w
  filter_upwards [h.eventually e.eventuallyEq_nhds,h.eventually (n.eventually (by simp)),
    (s.continuous.continuousAt.tendsto.comp h).eventually (m.eventually (by simp))] with r E N M
  simp only [Function.comp_apply,← s.rays]
  exact once s (M.differentiableAt (by norm_num)) (N.differentiableAt (by norm_num)) E v

end Ricci5.Relabel
