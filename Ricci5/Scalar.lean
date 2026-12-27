import Ricci5.HeatKernel

/-! The time-dependent volume and ordinary forward heat kernel are explicit.
No existence of a geometric flow is asserted by the input structure. -/

noncomputable section
open MeasureTheory Filter Set
namespace Ricci5

/-- Qualitative heat representation. Its fields do not contain a quantitative
heat-kernel upper bound. -/
structure HeatEvolutionData {X : Type*} [MeasurableSpace X] (T : ℝ)
    (μ : ℝ → Measure X) (R ric : ℝ → X → ℝ) (K : ℝ → ℝ → X → X → ℝ) : Prop where
  kernel_integrable : ∀ {s t}, 0 ≤ s → s < t → t < T → ∀ x, Integrable (K s t x) (μ s)
  mass_one : ∀ {s t}, 0 ≤ s → s < t → t < T → ∀ x, ∫ y, K s t x y ∂(μ s) = 1
  initial_measurable : AEStronglyMeasurable (R 0) (μ 0)
  ricci_measurable : ∀ s ∈ Ico 0 T, AEStronglyMeasurable (ric s) (μ s)
  time_integrable : ∀ {t}, 0 < t → t < T → ∀ x,
    IntervalIntegrable (fun s => ∫ y, K s t x y * (ric s y)^2 ∂(μ s)) volume 0 t
  duhamel : ∀ {t}, 0 < t → t < T → ∀ x, R t x =
    (∫ y, K 0 t x y * R 0 y ∂(μ 0)) +
    2 * ∫ s in (0:ℝ)..t, ∫ y, K s t x y * (ric s y)^2 ∂(μ s)

structure HeatRepresentation {X : Type*} [MeasurableSpace X] (T : ℝ)
    (μ : ℝ → Measure X) (R ric : ℝ → X → ℝ) (K : ℝ → ℝ → X → X → ℝ) : Prop
    extends HeatEvolutionData T μ R ric K where
  sixth_integrable : ∀ s ∈ Ico 0 T, Integrable (fun y => (ric s y)^6) (μ s)

/-- Quantitative version used by the scalar estimate. -/
structure ForwardHeatData {X : Type*} [MeasurableSpace X] (T C : ℝ)
    (μ : ℝ → Measure X) (R ric : ℝ → X → ℝ) (K : ℝ → ℝ → X → X → ℝ) : Prop
    extends HeatRepresentation T μ R ric K where
  kernel_bounds : ∀ {s t}, 0 ≤ s → s < t → t < T → ∀ x,
    ∀ᵐ y ∂(μ s), 0 ≤ K s t x y ∧ K s t x y ≤ C*(t-s) ^ (-(5/2) : ℝ)

theorem heat_average_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {K v : X → ℝ}
    {M : ℝ} (hK : Integrable K μ) (hn : ∀ᵐ y ∂μ, 0 ≤ K y) (hm : ∫ y, K y ∂μ = 1)
    (hv : AEStronglyMeasurable v μ) (hb : ∀ y, |v y| ≤ M) :
    Integrable (fun y => K y*v y) μ ∧ |∫ y, K y*v y ∂μ| ≤ M := by
  have hdom : ∀ᵐ y ∂μ, ‖K y*v y‖ ≤ M*K y := by
    filter_upwards [hn] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hb y) hy
  have hi := (hK.const_mul M).mono' (hK.aestronglyMeasurable.mul hv) hdom
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y, ‖K y*v y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, M*K y ∂μ := integral_mono_ae hi.norm (hK.const_mul M) hdom
    _ = _ := by rw [integral_const_mul, hm, mul_one]

theorem HeatRepresentation.source_time_nonneg {X : Type*} [MeasurableSpace X]
    {T t : ℝ} {μ : ℝ → Measure X} {R ric : ℝ → X → ℝ} {K : ℝ → ℝ → X → X → ℝ}
    (d : HeatRepresentation T μ R ric K) (ht : 0 < t) (hT : t < T) (x : X)
    (hpos : ∀ s ∈ Ioo 0 t, ∀ᵐ y ∂(μ s), 0 ≤ K s t x y) :
    0 ≤ ∫ s in (0:ℝ)..t, ∫ y, K s t x y * (ric s y)^2 ∂(μ s) := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.le
    (intervalIntegrable_const (c := (0:ℝ))) (d.time_integrable ht hT x) (fun s hs => ?_)
  · simpa using h
  · exact integral_nonneg_of_ae ((hpos s hs).mono fun y hy => mul_nonneg hy (sq_nonneg _))

/-- The initial scalar bound and positive heat representation imply R ≥ -M₀
before using any smoothing estimate. This lower bound enters the Nash argument. -/
theorem scalar_lower_of_heat_representation {X : Type*} [MeasurableSpace X]
    {T M₀ : ℝ} {μ : ℝ → Measure X} {R ric : ℝ → X → ℝ} {K : ℝ → ℝ → X → X → ℝ}
    (d : HeatRepresentation T μ R ric K)
    (hpos : ∀ {s t}, 0 ≤ s → s < t → t < T → ∀ x, ∀ᵐ y ∂(μ s), 0 ≤ K s t x y)
    (hinit : ∀ x, |R 0 x| ≤ M₀) : ∀ t ∈ Ico 0 T, ∀ x, -M₀ ≤ R t x := by
  intro t ht x
  obtain rfl | hp := ht.1.eq_or_lt
  · exact (abs_le.mp (hinit x)).1
  have h₀ := (heat_average_bound (d.kernel_integrable (le_refl 0) hp ht.2 x)
    (hpos (le_refl 0) hp ht.2 x) (d.mass_one (le_refl 0) hp ht.2 x)
    d.initial_measurable hinit).2
  have hI := d.source_time_nonneg hp ht.2 x (fun _ hs => hpos hs.1.le hs.2 ht.2 x)
  rw [d.duhamel hp ht.2 x]
  linarith only [(abs_le.mp h₀).1, hI]

/-- `ric` denotes the norm of the Ricci tensor when instantiated by a flow.
`M` bounds its sixth spatial moment, not the pointwise size of the Ricci tensor. -/
theorem scalar_bound_of_forward_heat {X : Type*} [MeasurableSpace X]
    {T C M M₀ : ℝ} {μ : ℝ → Measure X} {R ric : ℝ → X → ℝ} {K : ℝ → ℝ → X → X → ℝ}
    (data : ForwardHeatData T C μ R ric K) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hinit : ∀ x, |R 0 x| ≤ M₀)
    (hsix : ∀ s ∈ Ico 0 T, (∫ y, (ric s y)^6 ∂(μ s)) ≤ M) :
    ∀ t ∈ Ico 0 T, ∀ x,
      |R t x| ≤ M₀ + 12*C ^ (1/3 : ℝ)*M ^ (1/3 : ℝ)*T ^ (1/6 : ℝ) := by
  intro t ht x
  have hT : 0 ≤ T := ht.1.trans ht.2.le
  obtain rfl | htpos := ht.1.eq_or_lt
  · exact (hinit x).trans (le_add_of_nonneg_right (by positivity))
  let F (s : ℝ) := ∫ y, K s t x y * (ric s y)^2 ∂(μ s)
  let D := C ^ (1/3 : ℝ) * M ^ (1/3 : ℝ)
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hM _)
  have hF : ∀ s ∈ Ioo 0 t, F s ≤ D*(t-s) ^ (-(5/6) : ℝ) := by
    intro s hs
    have hu : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hlag : 0 ≤ t-s := sub_nonneg.mpr hs.2.le
    have hks := data.kernel_bounds hs.1.le hs.2 ht.2 x
    have h := kernel_source_bound (K := K s t x) (f := fun y => (ric s y)^2) (M := M)
      (mul_nonneg hC (Real.rpow_nonneg hlag _)) (data.kernel_integrable hs.1.le hs.2 ht.2 x)
      hks (data.mass_one hs.1.le hs.2 ht.2 x) ((data.ricci_measurable s hu).pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _)
      (by simpa only [← pow_mul] using data.sixth_integrable s hu)
      (by simpa only [← pow_mul] using hsix s hu)
    apply h.trans_eq
    dsimp [D]
    rw [Real.mul_rpow hC (Real.rpow_nonneg hlag _), ← Real.rpow_mul hlag]
    norm_num
    ring
  have hFi : IntervalIntegrable F volume 0 t := data.time_integrable htpos ht.2 x
  have hI := duhamel_time_bound htpos.le hFi hF
  have hI0 : 0 ≤ ∫ s in (0:ℝ)..t, F s := data.toHeatRepresentation.source_time_nonneg
    htpos ht.2 x (fun _ hs => (data.kernel_bounds hs.1.le hs.2 ht.2 x).mono fun _ h => h.1)
  have h₀ := (heat_average_bound (data.kernel_integrable (le_refl 0) htpos ht.2 x)
    ((data.kernel_bounds (le_refl 0) htpos ht.2 x).mono fun _ h => h.1)
    (data.mass_one (le_refl 0) htpos ht.2 x) data.initial_measurable hinit).2
  have htime := Real.rpow_le_rpow ht.1 ht.2.le (by norm_num : 0 ≤ (1/6 : ℝ))
  have hfinal : 6*D*t ^ (1/6 : ℝ) ≤ 6*D*T ^ (1/6 : ℝ) :=
    mul_le_mul_of_nonneg_left htime (by positivity)
  rw [data.duhamel htpos ht.2 x]
  change |(∫ y, K 0 t x y * R 0 y ∂(μ 0)) + 2 * ∫ s in (0:ℝ)..t, F s| ≤ _
  calc
    _ ≤ |∫ y, K 0 t x y * R 0 y ∂(μ 0)| + |2 * ∫ s in (0:ℝ)..t, F s| := abs_add_le _ _
    _ ≤ M₀ + 2 * (6*D*T ^ (1/6 : ℝ)) := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hI0)]
      exact add_le_add h₀ (mul_le_mul_of_nonneg_left (hI.trans hfinal) (by norm_num))
    _ = _ := by dsimp [D]; ring

end Ricci5
