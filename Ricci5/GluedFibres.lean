import Ricci5.AnnularRicci
import Ricci5.Fibres
import Ricci5.ShellVolume

/-! Construct the direct shell bounds and slice integrability from the
resolved fibre charts and the four reference Ricci terms. -/

noncomputable section
open MeasureTheory Set Filter
namespace Ricci5
open EguchiHanson

def shellVolumeConstant (D : ℝ) : ℝ := Real.sqrt (24*D^4) * (15*Real.pi^2/4)

/-- A fixed cap chart on each fibre describes all its dyadic shells. The
set domain permits truncation by the outer boundary. Its volume identity
includes coverage up to null sets and any coordinate seams. Each matrix
records the perturbed fibre metric in the model orthonormal coframe. -/
structure GluedFibreSlice {X : Type*} [MeasurableSpace X] (Y Z : Type*)
    [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) (ν : Measure Z)
    (ric : X → ℝ) (K : ℝ) (m : ℕ) extends FibreSliceData Y Z ν K m where
  embed : Z → Y → X
  restrict_ricci : ∀ z, ∀ᵐ y ∂(measure z), ric (embed z y) = fibreRic z y
  volume_disintegration : ∀ f : X → ENNReal, AEMeasurable f μ →
    (∫⁻ x, f x ∂μ) = ∫⁻ z, ENNReal.ofReal (lapse z) * (∫⁻ y, f (embed z y) ∂(measure z)) ∂ν
  comparison : ℝ
  one_le_comparison : 1 ≤ comparison
  ricci_constant : 5*comparison*comparison^(12/5:ℝ) ≤ K
  volume_constant : shellVolumeConstant comparison ≤ K
  small_radius : ∀ z, radius z ≤ 1
  slow_positive : ∀ z, 0 < slowScale z
  small_slow : ∀ z, slowScale z ≤ 1
  curvature_terms : ∀ z i j, ∀ᵐ y ∂((measure z).restrict (shell z i j)), ∃ s : ℝ,
    0 < s ∧ radius z*2^j ≤ comparison*s ∧ |fibreRic z y| ≤ comparison * annularRicciBound (radius z) (slowScale z) s
  domain : Z → Fin 16 → Set Space4
  components : Z → Fin 16 → Space4 → Mat4
  component_bound : ∀ z i, ∀ x ∈ domain z i, radius z < x 0 → ∀ k l, |components z i x k l| ≤ comparison
  measurable_density : ∀ z i j, AEStronglyMeasurable
    ((domain z i).indicator (chartDensity (radius z) (components z i))) (shellMeasure (radius z*2^j))
  coordinate_volume : ∀ z i j, (measure z).real (shell z i j) =
    ∫ x, (domain z i).indicator (chartDensity (radius z) (components z i)) x ∂(shellMeasure (radius z*2^j))

namespace GluedFibreSlice
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Z} {ric : X → ℝ} {K : ℝ} {m : ℕ}
  (F : GluedFibreSlice Y Z μ ν ric K m)

private theorem shell_base (z : Z) (j : ℕ) : F.radius z ≤ F.radius z*2^j :=
  le_mul_of_one_le_right (F.radius_pos z).le (one_le_pow₀ (by norm_num))

theorem volume_bound (z : Z) (i : Fin 16) (j : ℕ) :
    (F.measure z).real (F.shell z i j) ≤ K*(F.radius z*2^j)^4 := by
  have hparam := F.shell_base z j
  rw [F.coordinate_volume]
  apply (perturbed_shell_volume_le (F.radius_pos z) hparam (F.domain z i) (F.components z i) _
    (F.measurable_density z i j)).trans (mul_le_mul_of_nonneg_right F.volume_constant (by positivity))
  filter_upwards [shellMeasure_radius (F.radius z*2^j)] with x hx
  exact fun hu => F.component_bound z i x hu (hparam.trans_lt hx)

theorem pointwise_bound (z : Z) (i : Fin 16) (j : ℕ) :
    ∀ᵐ y ∂((F.measure z).restrict (F.shell z i j)), |F.fibreRic z y| ≤
      K*(1+capEnvelope (F.radius z) (F.slowScale z) (F.radius z*2^j)) := by
  have hD := zero_lt_one.trans_le F.one_le_comparison
  have hpow := Real.one_le_rpow F.one_le_comparison (by norm_num : 0 ≤ (12/5:ℝ))
  have hb := (F.radius_pos z).trans_le (F.shell_base z j)
  filter_upwards [F.curvature_terms z i j] with y hy
  obtain ⟨s, hs, hcomp, hg⟩ := hy
  have hpre := annularRicciBound_le (F.radius_pos z) (F.small_radius z) (F.slow_positive z)
    (F.small_slow z) hs le_rfl
  have hE := envelope_at_comparable_radius (a := F.radius z) (L := F.slowScale z) hD hb hs hcomp
  have hEb : 0 ≤ capEnvelope (F.radius z) (F.slowScale z) (F.radius z*2^j) := by
    unfold capEnvelope
    positivity
  calc
    _ ≤ F.comparison * (5*(1+capEnvelope (F.radius z) (F.slowScale z) s)) :=
      hg.trans (mul_le_mul_of_nonneg_left hpre hD.le)
    _ ≤ F.comparison * (5*(F.comparison^(12/5:ℝ) +
        F.comparison^(12/5:ℝ)*capEnvelope (F.radius z) (F.slowScale z) (F.radius z*2^j))) := by gcongr
    _ = (5*F.comparison*F.comparison^(12/5:ℝ)) *
        (1+capEnvelope (F.radius z) (F.slowScale z) (F.radius z*2^j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right F.ricci_constant (by linarith)

theorem integrable_sixth_power (hK : 0 < K) (z : Z) :
    Integrable (fun y => (F.fibreRic z y)^6) (F.measure z) := by
  letI := F.finite z
  let E := capEnvelope (F.radius z) (F.slowScale z) (F.radius z)
  have ha := F.radius_pos z
  have hE : 0 ≤ E := by dsimp [E, capEnvelope]; positivity
  have hs : ∀ᵐ y ∂(F.measure z), ∀ i j, y ∈ F.shell z i j → |F.fibreRic z y| ≤ K*(1+E) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    apply (ae_restrict_iff' (F.shell_measurable z i j)).mp
    apply (F.pointwise_bound z i j).mono
    intro y hy
    apply hy.trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha (F.shell_base z j) (by norm_num))
      (by positivity : 0 ≤ (F.radius z)^2/(F.slowScale z)^2)
  have hmeas : MeasurableSet (⋃ i, ⋃ j, F.shell z i j) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion (F.shell_measurable z i)
  have hext := (ae_restrict_iff' hmeas.compl).mp (F.exterior z)
  apply (integrable_const ((K*(1+E))^6)).mono' ((F.ric_measurable z).pow 6)
  filter_upwards [hs, hext] with y hy hx
  have hb : |F.fibreRic z y| ≤ K*(1+E) := by
    by_cases h : y ∈ ⋃ i, ⋃ j, F.shell z i j
    · obtain ⟨i, j, hij⟩ := by simpa only [mem_iUnion] using h
      exact hy i j hij
    · exact (hx h).trans (by nlinarith [mul_nonneg hK.le hE])
  change ‖(F.fibreRic z y)^6‖ ≤ (K*(1+E))^6
  simpa only [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hb 6

def estimates (hK : 0 < K) : FibreSliceEstimates Y Z ν K m where
  toFibreSliceData := F.toFibreSliceData
  ric_integrable := F.integrable_sixth_power hK
  shell_pointwise := F.pointwise_bound
  shell_volume := F.volume_bound

/-- Tonelli disintegration is imposed on all nonnegative test functions.
It gives both true integrability on X and the real-valued moment identity. -/
theorem ambient_moment [IsFiniteMeasure ν] (hK : 0 < K) (hm : 15 ≤ m)
    (hr : AEStronglyMeasurable ric μ) :
    Integrable (fun x => (ric x)^6) μ ∧ (∫ x, (ric x)^6 ∂μ) =
      ∫ z, F.lapse z * (∫ y, (F.fibreRic z y)^6 ∂(F.measure z)) ∂ν := by
  let mass := fun z => ∫ y, (F.fibreRic z y)^6 ∂(F.measure z)
  have hmass (z : Z) : 0 ≤ mass z := integral_nonneg fun _ => by positivity
  have hd : ∀ᵐ z ∂ν, 0 ≤ F.lapse z * mass z :=
    F.lapse_bounds.mono fun z hz => mul_nonneg hz.1 (hmass z)
  have hi : Integrable (fun z => F.lapse z * mass z) ν := by
    apply (integrable_const (K*fibreBound K)).mono' F.density_measurable
    filter_upwards [F.lapse_bounds, hd] with z hz hnon
    rw [Real.norm_of_nonneg hnon]
    exact mul_le_mul hz.2 ((F.estimates hK).fibre_bound hK hm z) (hmass z) hK.le
  have hs : 0 ≤ᵐ[μ] fun x => (ric x)^6 := Eventually.of_forall fun _ => by positivity
  have he : (∫⁻ x, ENNReal.ofReal ((ric x)^6) ∂μ) = ENNReal.ofReal (∫ z, F.lapse z * mass z ∂ν) := by
    rw [F.volume_disintegration (fun x => ENNReal.ofReal ((ric x)^6)) ((hr.pow 6).aemeasurable.ennreal_ofReal),
      ofReal_integral_eq_lintegral_ofReal hi hd]
    apply lintegral_congr_ae
    filter_upwards [F.lapse_bounds] with z hz
    dsimp only [mass]
    rw [ENNReal.ofReal_mul hz.1, ofReal_integral_eq_lintegral_ofReal (F.integrable_sixth_power hK z)
      (Eventually.of_forall fun _ => by positivity)]
    apply congrArg (ENNReal.ofReal (F.lapse z) * ·)
    exact lintegral_congr_ae ((F.restrict_ricci z).mono fun _ hy => by simp only [hy])
  have hamb : Integrable (fun x => (ric x)^6) μ :=
    ⟨hr.pow 6, (hasFiniteIntegral_iff_ofReal hs).mpr (by rw [he]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hamb, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hamb hs] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hs) (integral_nonneg_of_ae hd)).mp he

def direct [IsFiniteMeasure ν] (hK : 0 < K) (hm : 15 ≤ m) (hr : AEStronglyMeasurable ric μ) :
    FibreSlice Y Z μ ν ric K m where
  toFibreSliceEstimates := F.estimates hK
  disintegration := (F.ambient_moment hK hm hr).2

end GluedFibreSlice
end Ricci5
