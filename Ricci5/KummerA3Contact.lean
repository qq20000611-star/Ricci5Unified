import Ricci5.KummerA3Normal
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Testing the covariant Hessian at a maximum of the bundle norm -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open scoped RealInnerProductSpace
namespace Core
variable {N : Type*}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
namespace Atlas
variable {b : Atlas N W E}

theorem Regular.support {f : N → W} (h : b.Regular f) {x : N}
    (peak : IsMaxOn (fun y => ‖b.u (f y)‖^2) univ x) (d : Four) :
    ⟪b.u (f x), b.DD x (f x) d d⟫ ≤ 0 := by
  let a := b.u (f x)
  let v := fun t : ℝ => t • d
  let g := fun t => ⟪a,b.val f x (v t)⟫
  let G := fun t => ⟪a,b.grad f x (v t) d⟫
  have hv (t : ℝ) : HasDerivAt v d t := by simpa [v] using! (hasDerivAt_id t).smul_const d
  have vz : v 0 = 0 := zero_smul _ _
  have near : Tendsto v (𝓝 0) (𝓝 0) := vz ▸ (hv 0).continuousAt.tendsto
  have maxg : IsLocalMax g 0 := by
    filter_upwards [near.eventually (b.short x)] with t ht
    have hn : ‖b.u (f (b.X x (v t)))‖ ≤ ‖a‖ := by
      have m : ‖b.u (f (b.X x (v t)))‖^2 ≤ ‖a‖^2 := peak (mem_univ _)
      nlinarith [norm_nonneg a]
    change ⟪a,b.val f x (v t)⟫ ≤ ⟪a,b.val f x (v 0)⟫
    rw [vz,show b.val f x 0 = a by simp [val,b.zero,b.id,a],real_inner_self_eq_norm_sq,sq]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((ht _).trans hn) (norm_nonneg _))
  have d1 : ∀ᶠ t in 𝓝 0, HasDerivAt g (G t) t := by
    filter_upwards [near.eventually (h.first x)] with t ht
    simpa [g,G,Function.comp_def] using!
      (hasDerivAt_const t a).inner ℝ (ht.comp_hasDerivAt t (hv t))
  have d2 : HasDerivAt G ⟪a,b.DD x (f x) d d⟫ 0 := by
    have h2 := h.second x
    rw [←vz] at h2
    simpa [G,Function.comp_def] using! (hasDerivAt_const (0:ℝ) a).inner ℝ
      ((h2.comp_hasDerivAt 0 (hv 0)).clm_apply (hasDerivAt_const (0:ℝ) d))
  have eq : deriv g =ᶠ[𝓝 0] G := d1.mono fun t ht => ht.deriv
  have step := FlatCone.line_second_nonpos maxg d1.self_of_nhds.continuousAt
  exact (d2.congr_of_eventuallyEq eq).deriv ▸ step

theorem Regular.inequality {f : N → W} (h : b.Regular f) {x : N}
    (peak : IsMaxOn (fun y => ‖b.u (f y)‖^2) univ x)
    (eq : b.heat x (f x) = 0) :
    2 * ⟪b.u (f x), b.dt (f x)⟫ ≤
      b.c * (2 * (⟪b.u (f x), b.dzz (f x)⟫ + ⟪b.dz (f x), b.dz (f x)⟫)) +
        (2*b.B) * ‖b.u (f x)‖^2 := by
  let u := b.u (f x)
  have laplace : ⟪u,b.lap x (f x)⟫ ≤ 0 := by
    rw [lap,inner_sum]
    exact Finset.sum_nonpos fun i _ => h.support peak _
  have pot : ⟪u,b.V x u⟫ ≤ b.B * ‖u‖^2 := calc
    _ ≤ ‖u‖ * (b.B * ‖u‖) := (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (((b.V x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (b.potential x) (norm_nonneg _))) (norm_nonneg _))
    _ = _ := by ring
  unfold heat at eq
  rw [sub_eq_zero] at eq
  rw [sub_eq_iff_eq_add.mp eq,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  dsimp [u] at pot laplace
  linarith [mul_nonneg b.positive.le (sq_nonneg ‖b.dz (f x)‖)]

end Atlas
end Core
end Ricci5.Kummer.MovingCap
