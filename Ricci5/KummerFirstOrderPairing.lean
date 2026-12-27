import Ricci5.KummerFirstOrderApproximation

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Convergence on continuous compactly supported tests, with an explicit
modulus-of-continuity error before passage to the limit. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open scoped Convolution
open ContinuousLinearMap MeasureTheory.Measure


theorem chart_pair_error {f κ g : C2 → ℝ} (hf : Integrable f windowHaar)
    (hk : ChartKernel κ) (cg : Continuous g) (sg : HasCompactSupport g)
    {ε : ℝ} (control : ∀ x y, x-y ∈ tsupport κ → |g x - g y| ≤ ε) :
    |(∫ x, chartMollify f κ x * g x ∂windowHaar) - (∫ y, f y * g y ∂windowHaar)| ≤
      (∫ y, |f y| ∂windowHaar) * ε := by
  let μ := windowHaar.prod windowHaar
  let W (p : C2 × C2) := f p.2 * κ (p.1-p.2)
  have ik := hk.smooth.continuous.integrable_of_hasCompactSupport (μ:=windowHaar) hk.compact
  have iw : Integrable W μ := hf.convolution_integrand (lsmul ℝ ℝ) ik
  obtain ⟨b,hb⟩ := sg.isCompact.exists_bound_of_continuousOn cg.continuousOn
  have bg (x) : ‖g x‖ ≤ max b 0 := by
    by_cases hx : x ∈ tsupport g
    · exact (hb x hx).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    exact le_max_right _ _
  have i₁ : Integrable (fun p => W p * g p.1) μ :=
    iw.mul_bdd (cg.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p => bg p.1)
  have i₂ : Integrable (fun p => W p * g p.2) μ :=
    iw.mul_bdd (cg.comp continuous_snd).aestronglyMeasurable (ae_of_all _ fun p => bg p.2)
  have e₁ : (∫ p, W p * g p.1 ∂μ) = ∫ x, chartMollify f κ x * g x ∂windowHaar := by
    rw [integral_prod _ i₁]
    simp only [W,integral_mul_const,chartMollify_eval]
  have e₂ : (∫ p, W p * g p.2 ∂μ) = ∫ y, f y * g y ∂windowHaar := by
    rw [integral_prod_symm _ i₂]
    simp only [W,integral_mul_const,integral_const_mul,integral_sub_right_eq_self,hk.mass,mul_one]
  have e₃ : (∫ p, |W p| ∂μ) = ∫ y, |f y| ∂windowHaar := by
    rw [integral_prod_symm _ iw.abs]
    simp only [W,abs_mul,abs_of_nonneg (hk.nn _),integral_const_mul,
      integral_sub_right_eq_self,hk.mass,mul_one]
  rw [←e₁,←e₂,←e₃,←integral_sub i₁ i₂,←integral_mul_const,←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (iw.abs.mul_const ε)
  apply ae_of_all
  intro p
  simp only [Real.norm_eq_abs,←mul_sub,abs_mul]
  by_cases hp : p.1 - p.2 ∈ tsupport κ
  · exact mul_le_mul_of_nonneg_left (control _ _ hp) (abs_nonneg _)
  · simp [W,image_eq_zero_of_notMem_tsupport hp]

theorem ChartKernel.shrink {κ : C2 → ℝ} (h : ChartKernel κ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ tsupport (chartDilate κ t), ‖z‖ < δ := by
  have co : Continuous (fun p : ℝ × C2 => ‖p.1 • p.2‖) := by fun_prop
  have sub : ({0} : Set ℝ) ×ˢ tsupport κ ⊆ {p : ℝ × C2 | ‖p.1 • p.2‖ < δ} := by
    rintro ⟨t,y⟩ ⟨ht,_⟩
    change t = 0 at ht
    simpa [ht] using hd
  obtain ⟨u,v,hu,_,hi,hj,hv⟩ := generalized_tube_lemma isCompact_singleton
    h.compact.isCompact (isOpen_lt co continuous_const) sub
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hi (mem_singleton 0))),
    self_mem_nhdsWithin] with t htu ht
  intro z hz
  obtain ⟨y,hy,rfl⟩ := chartDilate_support h.compact (show 0 < t from ht) hz
  exact hv (show (t,y) ∈ u ×ˢ v from ⟨htu,hj hy⟩)

theorem chart_pair_tendsto {f κ g : C2 → ℝ} (hf : Integrable f windowHaar)
    (hk : ChartKernel κ) (cg : Continuous g) (sg : HasCompactSupport g) :
    Tendsto (fun t => ∫ x, chartMollify f (chartDilate κ t) x * g x ∂windowHaar)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y, f y * g y ∂windowHaar)) := by
  let b := ∫ y, |f y| ∂windowHaar
  have nb : 0 ≤ b := integral_nonneg fun _ => abs_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < ε/(b+1) := by positivity
  obtain ⟨δ,hd,uc⟩ := Metric.uniformContinuous_iff.mp (sg.uniformContinuous_of_continuous cg) _ hp
  filter_upwards [hk.shrink hd,self_mem_nhdsWithin] with t ht tp
  rw [Real.dist_eq]
  have h (x y : C2) (hy : x-y ∈ tsupport (chartDilate κ t)) : |g x - g y| ≤ ε/(b+1) := by
    rw [←Real.dist_eq]
    exact (uc (by rw [dist_eq_norm]; exact ht _ hy)).le
  apply (chart_pair_error hf (hk.dilate tp) cg sg h).trans_lt
  calc
    b * (ε / (b + 1)) < (b+1) * (ε / (b + 1)) := by nlinarith
    _ = ε := mul_div_cancel₀ _ (by positivity)

end Ricci5.Kummer.Forms.IndependentMarking
