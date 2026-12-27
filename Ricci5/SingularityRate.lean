import Ricci5.GluedCap

/-! Blow-up rate along the central fibre if its parabolic weight is measured
in physical time. The clock comparison below uses the axial speed integral. -/

noncomputable section
open Filter Set Topology MeasureTheory
namespace Ricci5

/-- For dt = ℓ(τ)² dτ with ℓ² ≥ c, the remaining normalized time is
at most (T-t)/c. No differentiability at the singular endpoint is used. -/
theorem physical_weight_comparison {τ σ t T c H ρ : ℝ} (ℓ : ℝ → ℝ) (hτ : τ ≤ σ)
    (hc : 0 < c) (hH : 0 ≤ H) (hρ : ρ^2 ≤ H*(σ-τ))
    (hi : IntervalIntegrable (fun u => (ℓ u)^2) volume τ σ)
    (hl : ∀ u ∈ Ioo τ σ, c ≤ (ℓ u)^2) (hclock : T-t = ∫ u in τ..σ, (ℓ u)^2) :
    ρ^2 ≤ (H/c)*(T-t) := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hτ (intervalIntegrable_const (c := c)) hi hl
  rw [intervalIntegral.integral_const, ← hclock, smul_eq_mul] at h
  apply hρ.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  calc
    H*(σ-τ)*c = H*((σ-τ)*c) := by ring
    _ ≤ H*(T-t) := mul_le_mul_of_nonneg_left h hH

namespace GluedCap
variable {X : Type*} {T : ℝ} {q : ℝ → X → ℝ} (cap : GluedCap T q)

theorem ambient_curvature_limit :
    Tendsto (fun t => cap.scale t^2 * cap.ambient t) (𝓝[<] T) (𝓝 (-(1/32) : ℝ)) :=
  gauss_rescaled_sectional_limit cap.intrinsic_curvature_limit cap.modelCap.shrinkingCap.ii11_small
    cap.modelCap.shrinkingCap.ii22_small cap.modelCap.shrinkingCap.ii12_small cap.gauss

/-- The lower rate already holds at the marked point, before taking a supremum. -/
theorem marked_curvature_rate {H : ℝ} (hH : 0 < H)
    (hclock : ∀ᶠ t in 𝓝[<] T, (cap.axial.weight t)^2 ≤ H*(T-t)) :
    ∀ᶠ t in 𝓝[<] T, 1/(64*cap.axial.radiusConstant^2*H^cap.axial.order) ≤
      (T-t)^cap.axial.order * q t (cap.point t) := by
  have hlim := cap.ambient_curvature_limit.abs
  rw [show |(-(1/32):ℝ)| = (1/32:ℝ) by norm_num] at hlim
  have hgap := hlim.eventually_const_lt (by norm_num : (1/64:ℝ) < 1/32)
  filter_upwards [hgap, hclock, cap.axial.radius_bound, cap.axial.scale_pos,
    cap.axial.weight_pos, cap.sectional_bound, self_mem_nhdsWithin] with t hg hc hr ha hw hq htime
  have hdt : 0 < T-t := sub_pos.mpr htime
  have hA := cap.axial.radiusConstant_pos
  have hsize : cap.scale t^2 ≤ cap.axial.radiusConstant^2 * H^cap.axial.order * (T-t)^cap.axial.order := by
    calc
      _ ≤ (cap.axial.radiusConstant*(cap.axial.weight t)^cap.axial.order)^2 := pow_le_pow_left₀ ha.le hr 2
      _ = cap.axial.radiusConstant^2 * ((cap.axial.weight t)^2)^cap.axial.order := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm cap.axial.order 2]
      _ ≤ cap.axial.radiusConstant^2 * (H*(T-t))^cap.axial.order := by gcongr
      _ = _ := by rw [mul_pow, mul_assoc]
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)] at hg
  have hg' := hg.le.trans (mul_le_mul hsize hq (abs_nonneg _) (by positivity))
  apply (div_le_iff₀ (by positivity : 0 < 64*cap.axial.radiusConstant^2*H^cap.axial.order)).mpr
  calc
    1 = 64*(1/64:ℝ) := by norm_num
    _ ≤ 64*((cap.axial.radiusConstant^2*H^cap.axial.order*(T-t)^cap.axial.order)*q t (cap.point t)) :=
      mul_le_mul_of_nonneg_left hg' (by norm_num)
    _ = _ := by ring

end GluedCap

/-- A polynomial lower rate of order at least two forces the full Type-II
limit (T-t)*peak(t) → +∞, including times outside a chosen sequence. -/
theorem typeII_of_polynomial_rate {T c : ℝ} {m : ℕ} {P : ℝ → ℝ} (hc : 0 < c) (hm : 2 ≤ m)
    (h : ∀ᶠ t in 𝓝[<] T, c ≤ (T-t)^m * P t) :
    Tendsto (fun t => (T-t)*P t) (𝓝[<] T) atTop := by
  have he : 0 < m-1 := by omega
  have hδ : Tendsto (fun t : ℝ => T-t) (𝓝[<] T) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] T) (𝓝 T)).const_sub T
  have hp : Tendsto (fun t => (T-t)^(m-1)) (𝓝[<] T) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [zero_pow he.ne'] using hδ.pow (m-1),
      (show ∀ᶠ t in 𝓝[<] T, t < T from self_mem_nhdsWithin).mono fun _ ht =>
        pow_pos (sub_pos.mpr ht) _⟩
  have hconst : Tendsto (fun _ : ℝ => c) (𝓝[<] T) (𝓝 c) := tendsto_const_nhds
  apply tendsto_atTop_mono' (𝓝[<] T) _ (hconst.pos_mul_atTop hc hp.inv_tendsto_nhdsGT_zero)
  filter_upwards [h, self_mem_nhdsWithin] with t ht htime
  change c * ((T-t)^(m-1))⁻¹ ≤ (T-t)*P t
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos (sub_pos.mpr htime) _)]
  calc
    c ≤ (T-t)^m*P t := ht
    _ = ((T-t)*P t)*(T-t)^(m-1) := by
      conv_lhs => rw [show m = (m-1)+1 by omega, pow_succ]
      ring

theorem peak_rate_of_gluing {X : Type*} [TopologicalSpace X] [CompactSpace X] [ChartedSpace Space5 X]
    {T : ℝ} (hT : 0 < T) (g : ChartRicciFlow X T) (cap : GluedCap T g.riemannNorm)
    (hcont : ∀ t ∈ Ico 0 T, Continuous (g.riemannNorm t)) {H : ℝ} (hH : 0 < H)
    (hclock : ∀ᶠ t in 𝓝[<] T, (cap.axial.weight t)^2 ≤ H*(T-t)) :
    (∀ᶠ t in 𝓝[<] T, 1/(64*cap.axial.radiusConstant^2*H^cap.axial.order) ≤
      (T-t)^cap.axial.order * g.peak t) ∧ Tendsto (fun t => (T-t)*g.peak t) (𝓝[<] T) atTop := by
  have h := cap.marked_curvature_rate hH hclock
  have hp : ∀ᶠ t in 𝓝[<] T, 1/(64*cap.axial.radiusConstant^2*H^cap.axial.order) ≤
      (T-t)^cap.axial.order * g.peak t := by
    filter_upwards [h, Ico_mem_nhdsLT hT] with t ht htime
    exact ht.trans (mul_le_mul_of_nonneg_left
      (le_csSup (isCompact_range (hcont t htime)).bddAbove (mem_range_self (cap.point t)))
      (pow_nonneg (sub_nonneg.mpr htime.2.le) _))
  have hA := cap.axial.radiusConstant_pos
  exact ⟨hp, typeII_of_polynomial_rate (by positivity) (le_trans (by decide) cap.axial.order_ge) hp⟩

end Ricci5
