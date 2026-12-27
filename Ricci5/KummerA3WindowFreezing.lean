import Ricci5.KummerA3WeightLimit

/-! # Ratios bounded simultaneously on every point of a rescaled window -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
namespace Scales
open LogScale
variable {D : ℕ → Type*} {s : Scales D} {C : ℝ}
variable {ι : Type*} {l : Filter ι} {m : ι → ℕ} {x y : ∀ i, D (m i)}
variable {r t b : ι → ℝ} {ρ w : ℝ}

theorem twice (s : Scales D) {f : ∀ n, D n → ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n in atTop, ∀ u v, s.Connects f C n u v → f n v / f n u ≤ 2 := by
  have small : Tendsto (fun n => rate C (2*s.slow n)) atTop (𝓝 0) := by
    simpa only [rate,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using
      ((s.freezes.const_mul 2).add ((s.freezes.const_mul 2).pow 2)).const_mul C
  filter_upwards [small.eventually (gt_mem_nhds (Real.log_pos (by norm_num : (1:ℝ)<2)))]
    with n hn u v h
  have le := (le_abs_self _).trans ((variation hc h hn).trans hn.le)
  obtain ⟨γ,rfl,rfl,_,p⟩ := h
  have hp := div_pos (p.pos 1 (right_mem_Icc.mpr zero_le_one))
    (p.pos 0 (left_mem_Icc.mpr zero_le_one))
  exact (Real.log_le_log_iff hp (by norm_num)).mp le

/-- No assumption of a separate derivative bound for A. The filter
    runs over all bad pairs if the assertion fails. -/
theorem twice_A (s : Scales D) (hc : 0 ≤ C) :
    ∀ᶠ n in atTop, ∀ u v, s.Connects s.a C n u v → s.A n v / s.A n u ≤ 2 := by
  by_contra h
  have freq : ∃ᶠ n in atTop, ∃ u v, s.Connects s.a C n u v ∧ 2 < s.A n v / s.A n u := by
    simpa only [Filter.Frequently,not_exists,not_and,not_lt] using h
  obtain ⟨φ,strict,H⟩ := extraction_of_frequently_atTop freq
  choose x y p bad using H
  have bound := (frozen_A (m:=φ) (x:=x) (y:=y) hc strict.tendsto_atTop
    (Eventually.of_forall p)).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))
  obtain ⟨i,e⟩ := bound.exists
  exact (bad i).not_ge e.le

theorem window (s : Scales D) (hc : 0 ≤ C) :
    ∀ᶠ n in atTop, ∀ u v, s.Connects s.a C n u v →
      ∀ r t w k : ℝ, 0 ≤ r → 0 ≤ t → 0 < w → 0 ≤ k →
      w * (s.a n u + r) ≤ k * (s.a n v + t) →
      s.ω n v t / s.ω n u r ≤ s.weightCost k * w ^ (-s.σ) := by
  filter_upwards [s.twice (f:=s.a) hc,s.twice_A hc] with n h g u v p r t w k hr ht hw hk
  exact weight_le hr ht hw hk (h u v p) (g u v p)

end Scales

end Ricci5.Kummer.MovingCap
