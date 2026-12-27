import Ricci5.Shells

/-! The hypotheses are the slice estimates to be obtained from the Kummer
construction. Each bound on the Ricci norm is pointwise on a shell or on the
exterior. The resulting global sixth-moment bound is proved below. -/

noncomputable section
open MeasureTheory Set
namespace Ricci5

/-- One time slice. The fixed base measure is shared by all slices when the
theorem is applied to a flow. All geometric constants may be enlarged to K. -/
structure FibreSliceData (Y Z : Type*) [MeasurableSpace Y] [MeasurableSpace Z]
    (ν : Measure Z) (K : ℝ) (m : ℕ) where
  measure : Z → Measure Y
  finite : ∀ z, IsFiniteMeasure (measure z)
  fibreRic : Z → Y → ℝ
  radius : Z → ℝ
  slowScale : Z → ℝ
  weight : Z → ℝ
  lapse : Z → ℝ
  shell : Z → Fin 16 → ℕ → Set Y
  radius_pos : ∀ z, 0 < radius z
  weight_bounds : ∀ z, 0 < weight z ∧ weight z ≤ 1
  radius_bound : ∀ z, radius z ≤ K*(weight z)^m
  slow_bound : ∀ z, (1/K)*(weight z)^2 ≤ slowScale z
  fibre_volume : ∀ z, (measure z).real univ ≤ K
  ric_measurable : ∀ z, AEStronglyMeasurable (fibreRic z) (measure z)
  shell_measurable : ∀ z i j, MeasurableSet (shell z i j)
  shells_disjoint : ∀ z i, Pairwise (fun j k => Disjoint (shell z i j) (shell z i k))
  caps_disjoint : ∀ z, Pairwise (fun i k => Disjoint (⋃ j, shell z i j) (⋃ j, shell z k j))
  exterior : ∀ z, ∀ᵐ y ∂((measure z).restrict (⋃ i, ⋃ j, shell z i j)ᶜ), |fibreRic z y| ≤ K
  lapse_bounds : ∀ᵐ z ∂ν, 0 ≤ lapse z ∧ lapse z ≤ K
  density_measurable : AEStronglyMeasurable
    (fun z => lapse z * ∫ y, (fibreRic z y)^6 ∂(measure z)) ν

/-- The direct estimates used by the sixth-moment proof. -/
structure FibreSliceEstimates (Y Z : Type*) [MeasurableSpace Y] [MeasurableSpace Z]
    (ν : Measure Z) (K : ℝ) (m : ℕ) extends FibreSliceData Y Z ν K m where
  ric_integrable : ∀ z, Integrable (fun y => (fibreRic z y)^6) (measure z)
  shell_pointwise : ∀ z i j, ∀ᵐ y ∂((measure z).restrict (shell z i j)),
    |fibreRic z y| ≤ K*(1 + capEnvelope (radius z) (slowScale z) (radius z*2^j))
  shell_volume : ∀ z i j, (measure z).real (shell z i j) ≤ K*(radius z*2^j)^4

structure FibreSlice {X : Type*} [MeasurableSpace X] (Y Z : Type*)
    [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) (ν : Measure Z)
    (ric : X → ℝ) (K : ℝ) (m : ℕ) extends FibreSliceEstimates Y Z ν K m where
  disintegration : (∫ x, (ric x)^6 ∂μ) =
    ∫ z, lapse z * (∫ y, (fibreRic z y)^6 ∂(measure z)) ∂ν

/-- Uniform bound on one fibre, after summing the sixteen cap contributions. -/
def fibreBound (K : ℝ) : ℝ :=
  64*(K + 16*K*((K ^ (8/5 : ℝ)/(1/K)^12)*(1-(2:ℝ) ^ (-(52/5) : ℝ))⁻¹))*K^6

def sliceBound {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) (K : ℝ) : ℝ :=
  ν.real univ * (K*fibreBound K)

theorem dyadic_factor_nonneg : 0 ≤ (1-(2:ℝ) ^ (-(52/5) : ℝ))⁻¹ := by
  apply inv_nonneg.mpr
  exact sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le

theorem sliceBound_nonneg {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    {K : ℝ} (hK : 0 ≤ K) : 0 ≤ sliceBound ν K := by
  have := dyadic_factor_nonneg
  unfold sliceBound fibreBound
  positivity

theorem FibreSliceEstimates.fibre_bound {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {ν : Measure Z} {K : ℝ} {m : ℕ} (F : FibreSliceEstimates Y Z ν K m)
    (hK : 0 < K) (hm : 15 ≤ m) (z : Z) :
    (∫ y, (F.fibreRic z y)^6 ∂(F.measure z)) ≤ fibreBound K := by
  letI := F.finite z
  have hpoint (i : Fin 16) (j : ℕ) :
      ∀ᵐ y ∂((F.measure z).restrict (F.shell z i j)), |F.fibreRic z y / K| ≤
        1 + capEnvelope (F.radius z) (F.slowScale z) (F.radius z*2^j) := by
    filter_upwards [F.shell_pointwise z i j] with y hy
    rw [abs_div, abs_of_pos hK, div_le_iff₀ hK]
    simpa only [mul_comm K] using hy
  have hext : ∀ᵐ y ∂((F.measure z).restrict (⋃ i, ⋃ j, F.shell z i j)ᶜ),
      |F.fibreRic z y / K| ≤ 1 := by
    filter_upwards [F.exterior z] with y hy
    rwa [abs_div, abs_of_pos hK, div_le_iff₀ hK, one_mul]
  have hf := fibre_sixth_moment (F.measure z) (f := fun y => F.fibreRic z y / K)
    (F.radius_pos z) (zero_le_one : (0:ℝ) ≤ 1)
    (by simpa only [div_eq_mul_inv, Pi.mul_def] using (F.ric_measurable z).mul
          (aestronglyMeasurable_const (b := K⁻¹)))
    (by simpa only [div_pow] using (F.ric_integrable z).div_const (K^6))
    (F.shell z) (F.shell_measurable z) (F.shells_disjoint z) (F.caps_disjoint z)
    hpoint (F.shell_volume z) hext
  simp only [div_pow, integral_div, one_pow, one_mul] at hf
  have hscale := shell_scale_uniform (F.radius_pos z) (F.weight_bounds z).1 (F.weight_bounds z).2
    hK (one_div_pos.mpr hK) hm (F.radius_bound z) (F.slow_bound z)
  apply ((div_le_iff₀ (pow_pos hK 6)).mp hf).trans
  unfold fibreBound
  have := dyadic_factor_nonneg
  gcongr
  exact F.fibre_volume z

theorem FibreSlice.bound {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure ν]
    {ric : X → ℝ} {K : ℝ} {m : ℕ} (F : FibreSlice Y Z μ ν ric K m)
    (hK : 0 < K) (hm : 15 ≤ m) :
    (∫ x, (ric x)^6 ∂μ) ≤ sliceBound ν K := by
  apply sixth_moment_from_fibres μ ν ric
    (fun z => ∫ y, (F.fibreRic z y)^6 ∂(F.measure z)) F.lapse
    (Q := fibreBound K) (N := K) _ F.lapse_bounds F.density_measurable F.disintegration
  exact Filter.Eventually.of_forall fun z =>
    ⟨integral_nonneg (fun _ => by positivity), F.toFibreSliceEstimates.fibre_bound hK hm z⟩

end Ricci5
