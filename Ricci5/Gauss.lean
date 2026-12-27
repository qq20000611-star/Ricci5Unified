import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! The Gauss equation along a single field of fibre two-planes. The endpoint
is a genuine left limit, not a subsequential conclusion. -/

open Filter Set Topology
namespace Ricci5

/-- Scaled Gauss curvature has the same signed limit on the ambient plane. -/
theorem gauss_rescaled_sectional_limit {ι : Type*} {l : Filter ι}
    {a intrinsic ambient h₁₁ h₂₂ h₁₂ : ι → ℝ} {κ : ℝ}
    (hmodel : Tendsto (fun t => a t ^ 2 * intrinsic t) l (𝓝 κ))
    (h11 : Tendsto (fun t => a t * h₁₁ t) l (𝓝 0))
    (h22 : Tendsto (fun t => a t * h₂₂ t) l (𝓝 0))
    (h12 : Tendsto (fun t => a t * h₁₂ t) l (𝓝 0))
    (hgauss : ∀ᶠ t in l,
      intrinsic t = ambient t + h₁₁ t * h₂₂ t - h₁₂ t ^ 2) :
    Tendsto (fun t => a t ^ 2 * ambient t) l (𝓝 κ) := by
  have ht := (hmodel.sub (h11.mul h22)).add (h12.pow 2)
  simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at ht
  apply ht.congr'
  filter_upwards [hgauss] with t h
  rw [h]
  ring

/-- Inputs are the components of the *unscaled* second fundamental form. -/
theorem gauss_curvature_blowup {ι : Type*} {l : Filter ι}
    {a intrinsic ambient h₁₁ h₂₂ h₁₂ peak : ι → ℝ} {κ : ℝ}
    (hκ : κ ≠ 0) (ha : Tendsto a l (𝓝 0)) (hapos : ∀ᶠ t in l, 0 < a t)
    (hmodel : Tendsto (fun t => a t ^ 2 * intrinsic t) l (𝓝 κ))
    (h11 : Tendsto (fun t => a t * h₁₁ t) l (𝓝 0))
    (h22 : Tendsto (fun t => a t * h₂₂ t) l (𝓝 0))
    (h12 : Tendsto (fun t => a t * h₁₂ t) l (𝓝 0))
    (hgauss : ∀ᶠ t in l,
      intrinsic t = ambient t + h₁₁ t * h₂₂ t - h₁₂ t ^ 2)
    (hpeak : ∀ᶠ t in l, |ambient t| ≤ peak t) : Tendsto peak l atTop := by
  have hg := gauss_rescaled_sectional_limit hmodel h11 h22 h12 hgauss
  have hpos : Tendsto (fun t => a t ^ 2) l (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using ha.pow 2, hapos.mono fun t ht => sq_pos_of_pos ht⟩
  have hinfty := hg.abs.pos_mul_atTop (abs_pos.mpr hκ) hpos.inv_tendsto_nhdsGT_zero
  apply tendsto_atTop_mono' l _ hinfty
  filter_upwards [hapos, hpeak] with t ht h
  change |a t ^ 2 * ambient t| * (a t ^ 2)⁻¹ ≤ peak t
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  convert h using 1
  field_simp [ne_of_gt ht]

theorem no_continuous_peak_extension {T : ℝ} {peak : ℝ → ℝ}
    (h : Tendsto peak (𝓝[<] T) atTop) :
    ¬ ∃ f : ℝ → ℝ, ContinuousAt f T ∧ f =ᶠ[𝓝[<] T] peak := by
  rintro ⟨f, hf, hmatch⟩
  have hfin : Tendsto peak (𝓝[<] T) (𝓝 (f T)) :=
    (hf.continuousWithinAt.tendsto).congr' hmatch
  exact (not_tendsto_atTop_of_tendsto_nhds hfin) h

/-- The rescaled models can vary. Only a uniform lower bound for one absolute
intrinsic sectional curvature is needed, not convergence to a fixed signed value. -/
theorem gauss_blowup_of_gap {ι : Type*} {l : Filter ι}
    {a intrinsic ambient h₁₁ h₂₂ h₁₂ peak : ι → ℝ} {c : ℝ}
    (hc : 0 < c) (ha : Tendsto a l (𝓝 0)) (hapos : ∀ᶠ t in l, 0 < a t)
    (hgap : ∀ᶠ t in l, c ≤ |a t ^ 2 * intrinsic t|)
    (h11 : Tendsto (fun t => a t * h₁₁ t) l (𝓝 0))
    (h22 : Tendsto (fun t => a t * h₂₂ t) l (𝓝 0))
    (h12 : Tendsto (fun t => a t * h₁₂ t) l (𝓝 0))
    (hgauss : ∀ᶠ t in l,
      intrinsic t = ambient t + h₁₁ t * h₂₂ t - h₁₂ t ^ 2)
    (hpeak : ∀ᶠ t in l, |ambient t| ≤ peak t) : Tendsto peak l atTop := by
  let err (t : ι) := (a t*h₁₁ t)*(a t*h₂₂ t) - (a t*h₁₂ t)^2
  have herr : Tendsto err l (𝓝 0) := by simpa [err] using (h11.mul h22).sub (h12.pow 2)
  have hsmall : ∀ᶠ t in l, |err t| < c/2 :=
    herr.abs.eventually_lt_const (by simpa using half_pos hc)
  have ha2 : Tendsto (fun t => a t ^ 2) l (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ha.pow 2, hapos.mono fun t ht => sq_pos_of_pos ht⟩
  have hlarge := (tendsto_const_nhds (x := c/2) (f := l)).pos_mul_atTop
    (half_pos hc) ha2.inv_tendsto_nhdsGT_zero
  apply tendsto_atTop_mono' l _ hlarge
  filter_upwards [hapos, hgap, hsmall, hgauss, hpeak] with t ht hg he hG hP
  have hdecomp : a t^2*intrinsic t = a t^2*ambient t + err t := by
    rw [hG]; dsimp [err]; ring
  rw [hdecomp] at hg
  have hh := hg.trans (abs_add_le _ _)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)] at hh
  change c/2 * (a t ^ 2)⁻¹ ≤ peak t
  rw [← div_eq_mul_inv]
  refine ((div_le_iff₀ (sq_pos_of_pos ht)).mpr ?_).trans hP
  linarith [mul_comm (a t ^ 2) |ambient t|]

/-- A continuous curvature norm on a compact closed time slab has a uniform
upper bound. Hence a peak tending to infinity forbids such an extension. -/
theorem no_continuous_curvature_extension {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {T : ℝ} (hT : 0 < T) {q : ℝ → X → ℝ}
    (hpeak : Tendsto (fun t => sSup (range (q t))) (𝓝[<] T) atTop) :
    ¬ ∃ F : ℝ × X → ℝ, ContinuousOn F (Icc 0 T ×ˢ univ) ∧
      ∀ t ∈ Ico 0 T, ∀ x, F (t,x) = q t x := by
  rintro ⟨F, hF, hmatch⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set X))).bddAbove_image hF
  have he : ∀ᶠ t in 𝓝[<] T, 0 < t := (eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds
  have he' : ∀ᶠ t in 𝓝[<] T, t < T := self_mem_nhdsWithin
  obtain ⟨t, ⟨hlo, hhi⟩, hbig⟩ := ((he.and he').and (hpeak.eventually_gt_atTop B)).exists
  apply (not_lt_of_ge _ ) hbig
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  rw [← hmatch t ⟨hlo.le, hhi⟩ x]
  exact hB ⟨(t,x), ⟨⟨hlo.le, hhi.le⟩, mem_univ _⟩, rfl⟩

end Ricci5
