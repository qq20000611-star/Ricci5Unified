import Ricci5.KummerLinkMode

/-! The polar correction extends by zero. An interior derivative comparison avoids assuming its derivative is integrable at the poles. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


theorem pole_ratio {q : ℝ → ℝ} {x : ℝ} (hq : q x = 0)
    (hd : HasDerivAt q 0 x) (hs : sin x = 0) :
    ContinuousAt (fun y => q y / sin y) x := by
  have hc : cos x ≠ 0 := by
    intro h
    have hh := sin_sq_add_cos_sq x
    simp [h, hs] at hh
  rw [continuousAt_iff_punctured_nhds]
  have h := (hasDerivAt_iff_tendsto_slope.mp hd).div
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sin x)) hc
  simp only [hq, zero_div] at h ⊢
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hn : y ≠ x := hy
  change slope q x y / slope sin x y = q y / sin y
  simp only [slope_def_field, hq, hs, sub_zero]
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hn) _ _

def poleTerm (q : ℝ → ℝ) (x : ℝ) := cos x * q x ^ 2 / sin x ^ 2

theorem polar_cont {q : ℝ → ℝ} (cq : ContinuousOn q polar)
    (hb : ∀ x ∈ ({0, π} : Set ℝ), q x = 0 ∧ HasDerivAt q 0 x) :
    ContinuousOn (poleTerm q) polar := by
  intro x hx
  by_cases h : x ∈ ({0, π} : Set ℝ)
  · have hs : sin x = 0 := by
      simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with rfl | rfl <;> simp
    have hh := (continuous_cos.continuousAt (x := x)).mul
      ((pole_ratio (hb x h).1 (hb x h).2 hs).pow 2)
    have he : poleTerm q = cos * (fun y => q y / sin y) ^ 2 := by
      ext y; simp [poleTerm, div_pow, mul_div_assoc]
    rw [he]
    exact hh.continuousWithinAt
  · simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    have hs := sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hx.1 (Ne.symm h.1))
      (lt_of_le_of_ne hx.2 h.2)
    exact (continuous_cos.continuousWithinAt.mul ((cq x hx).pow 2)).div
      (continuous_sin.continuousWithinAt.pow 2) (pow_ne_zero 2 hs.ne')

theorem comparison {f g : ℝ → ℝ} (hi : IntegrableOn f polar)
    (hc : ContinuousOn g polar) (hb : g π = g 0)
    (hd : ∀ x ∈ Ioo 0 π, ∃ v, HasDerivAt g v x ∧ v ≤ f x) :
    0 ≤ ∫ x in polar, f x := by
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g' := deriv g) pi_pos.le hc
    (fun x hx => ((hd x hx).choose_spec.1.differentiableAt.hasDerivAt).hasDerivWithinAt)
    hi (fun x hx => by
      obtain ⟨v,d,e⟩ := hd x hx
      rw [d.deriv]
      exact e)
  rw [hb, sub_self, intervalIntegral.integral_of_le pi_pos.le, ← integral_Icc_eq_integral_Ioc] at h
  exact h


end Ricci5.EguchiHanson.Link.Mode
