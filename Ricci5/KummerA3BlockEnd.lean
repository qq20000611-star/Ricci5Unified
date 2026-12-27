import Ricci5.KummerA3Green
import Ricci5.KummerA3ALE
import Ricci5.EguchiHansonClosedEnd

/-! # From the factored equation to improved decay on an ALE end -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open MeasureTheory CapHeat
open Ricci5.CapMoments
namespace Core
variable {N : Type*} [MeasurableSpace N]
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {a : End N} {u : N → E} {W : N → H} {C : ℝ}
open Hopf FlatCone Exterior
local notation "∂ₓ" => LocalMetric.partialDeriv
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℝ}

/-- The scalar, trace and one-form blocks are grouped together.
    Their metric norm is g. Parallel identification of the other
    block supplies the components of the two-forms F₂. The linear
    readings of W are the radial derivative of g² by metricity
    and the exterior derivatives of the two-forms. -/
structure Blocks (a : End N) (u : N → E) (W : N → H)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (K : ℝ) where
  q : Source → N
  covers : ∀ x, 1 < a.R x → ∃ y, q y = x ∧ mass y = a.R x^2
  positive : 0 < K
  rough : Fin 6 → Source → ℝ
  g : Source → ℝ
  F₂ : Fin 3 → Components
  first : ∀ i, ALEComponent F (rough i) K
  second : ∀ l i j, ALEComponent F (F₂ l i j) K
  compare : ∀ x, 1 < mass x → ∀ B, 0 ≤ B →
    (∀ i, |rough i x| ≤ B) → |g x| ≤ K*B
  frame : ∀ x, 1 < mass x → ∀ B, 0 ≤ B →
    (∀ l i j, |F₂ l i j x| ≤ B) → ‖u (q x)‖ ≤ |g x| + K*B
  metric : ∀ η, mass η = 1 → ∀ t : ℝ, 1 < t → ∃ L : H →L[ℝ] ℝ,
    HasDerivAt (fun r : ℝ => g (r • η)^2) (L (W (q (t • η)))) t
  exterior : ∀ x, 1 < mass x → ∀ l i j k, ∃ L : H →L[ℝ] ℝ,
    ∂ₓ (F₂ l j k) i x + ∂ₓ (F₂ l k i) j x + ∂ₓ (F₂ l i j) k x = L (W (q x))

namespace Blocks
variable (b : Blocks a u W F K)

theorem growth {f : Source → ℝ} (e : ALEComponent F f K)
    {r : ℝ} {x : Source} (hr : 1 < r) (hx : mass x = r^2) :
    |f x| ≤ 2*(K+6*K^2)/r^2 := by
  apply (e.jets.square x (by nlinarith)).trans_eq
  rw [hx,Real.rpow_neg (sq_nonneg _),Real.rpow_one,div_eq_mul_inv]

theorem rough_bound {r : ℝ} {x : Source} (hr : 1 < r) (hx : mass x = r^2) :
    |b.g x| ≤ K * (2*(K+6*K^2)/r^2) := by
  have := b.positive
  exact b.compare x (by nlinarith) _ (by positivity) (fun i => growth (b.first i) hr hx)

include b in
theorem square (hc : 0 ≤ C) (core : ∀ x, a.R x = 1 → ‖u x‖ ≤ C) (x : N) :
    ‖u x‖ ≤ (C + 4*K*(K+6*K^2))/a.R x^2 := by
  have hk := b.positive
  rcases (a.core x).eq_or_lt with h|h
  · rw [←h,one_pow,div_one]
    exact (core x h.symm).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨y,hy,hm⟩ := b.covers x h
  have r := b.rough_bound h hm
  have f := b.frame y (by nlinarith) _ (by positivity : 0 ≤ 2*(K+6*K^2)/a.R x^2)
    (fun l i j => growth (b.second l i j) h hm)
  rw [hy] at f
  refine f.trans ((add_le_add r le_rfl).trans ?_)
  field_simp
  linarith

theorem rough_zero (zero : W = 0) {x : Source} {r : ℝ} (hr : 1 < r) (hx : mass x = r^2) :
    b.g x = 0 := by
  let η := r⁻¹ • x
  have rp : 0 < r := by linarith
  have hη : mass η = 1 := by
    unfold η
    rw [mass_scale,hx,inv_pow,inv_mul_cancel₀ (by positivity)]
  have d (t : ℝ) (ht : 1 < t) :
      HasDerivAt (fun s : ℝ => b.g (s • η)^2) (0:ℝ) t := by
    obtain ⟨L,h⟩ := b.metric η hη t ht
    simpa only [zero,Pi.zero_apply,map_zero] using h
  have lim : Tendsto (fun s : ℝ => b.g (s • η)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have up := ((tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).const_div_atTop
      (2*(K+6*K^2))).const_mul K
    rw [mul_zero] at up
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ up
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    rw [Real.norm_eq_abs]
    exact b.rough_bound ht (by rw [mass_scale,hη,mul_one])
  have lim2 : Tendsto (fun s : ℝ => b.g (s • η)^2) atTop (𝓝 0) := by
    simpa using! lim.pow 2
  have z := ray_bound (K:=0) (v:=fun _ => 0) d lim2
    (fun _ _ => by simp) hr
  rw [show r • η = x from smul_inv_smul₀ rp.ne' x] at z
  simpa using z

theorem closed (zero : W = 0) (l) : ClosedEnd (b.F₂ l) := by
  intro x hx i j k
  obtain ⟨L,h⟩ := b.exterior x hx l i j k
  simpa only [zero,Pi.zero_apply,map_zero] using h

include b in
theorem cube (hc : 0 ≤ C) (core : ∀ x, a.R x = 1 → ‖u x‖ ≤ C)
    (zero : W = 0) (x : N) :
    ‖u x‖ ≤ (C + K*(16*(1024*(K+6*K^2))/3))/a.R x^3 := by
  have hk := b.positive
  rcases (a.core x).eq_or_lt with h|h
  · rw [←h,one_pow,div_one]
    exact (core x h.symm).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨y,hy,hm⟩ := b.covers x h
  have f := b.frame y (by nlinarith) _
    (by positivity : 0 ≤ (16*(1024*(K+6*K^2))/3)/a.R x^3)
    (fun l i j => closed_end_decay (fun i j => (b.second l i j).jets.angular)
      (b.closed zero l) i j h hm)
  rw [hy,b.rough_zero zero h hm,abs_zero,zero_add] at f
  refine f.trans ?_
  field_simp
  linarith

end Blocks

end Core
end Ricci5.Kummer.MovingCap
