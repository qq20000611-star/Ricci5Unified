import Ricci5.KummerClippedLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform energy and exceptional-volume estimates for every smooth
iterate, before making any pointwise claim about the limiting Hessian. -/
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open Forms Variational CanonicalForm CapMetric DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem zero_potential_coefficients (P : BackgroundScale) (y : Resolved) :
    mongeLinear P (iteratedPotential P 0) y=0 ∧ mongeDensity P (iteratedPotential P 0) 0 y=0 := by
  let z := fun _ : Resolved => (0:ℝ)
  have hs : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) z := contMDiff_const
  change mongeLinear P (fun _ : Resolved => 0) y=0 ∧ mongeDensity P (fun _ : Resolved => 0) 0 y=0
  constructor
  · simpa only [zero_mul,add_zero] using mongeLinear_combine P hs hs 0 0 y
  · simpa only [zero_mul,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] using mongeDensity_polynomial P hs 0 0 y

theorem traceL2_zero (P : BackgroundScale) : traceL2 P (iteratedPotential P 0)=0 := by
  apply Lp.ext
  filter_upwards [traceL2_ae P (iteratedPotential P 0),Lp.coeFn_zero ℝ 2 (metricMeasure P)] with x hx hz
  rw [hx,hz]; exact (zero_potential_coefficients P x).1

theorem clippedFirst_trace (P : BackgroundScale) (η : ℝ) :
    traceL2 P (clippedIteration P η 1)=traceL2 P (iteratedPotential P 1) := by
  apply Lp.ext
  filter_upwards [traceL2_ae P (clippedIteration P η 1),traceL2_ae P (iteratedPotential P 1)] with x h g
  have q (y : Resolved) : clippedFunction P η (iteratedPotential P 0) y=0 := by
    change Radial.cutoff _*mongeDensity P (iteratedPotential P 0) 0 y=0
    rw [(zero_potential_coefficients P y).2,mul_zero]
  rw [h,g,first_iterate_linear]
  change mongeLinear P (clippedNext P η (iteratedPotential P 0)) x=_
  rw [(clippedNext_equation ..).2,clipMean]
  simp_rw [q]; simp

theorem clippedIteration_norm (P : BackgroundScale) {η : ℝ} (hη : 0<η)
    (small : clipConstant η≤1/2) (n : ℕ) :
    ‖traceL2 P (clippedIteration P η n)‖≤2*‖traceL2 P (iteratedPotential P 1)‖ := by
  let f := fun n => clippedIteration P η n
  let u := fun n => traceL2 P (f n)
  let b := ‖traceL2 P (iteratedPotential P 1)‖
  have hb : 0≤b := norm_nonneg _
  have u0 : u 0=0 := traceL2_zero P
  have u1 : ‖u 1‖=b := congrArg norm (clippedFirst_trace P η)
  have hM := cutoffDerivativeBound_spec.1
  have positive : 0≤clipConstant η := by dsimp [clipConstant]; positivity
  change ‖u n‖≤2*b
  induction n with
  | zero => rw [u0,norm_zero]; positivity
  | succ n ih =>
    have step : dist (u (n+1)) (u 1)≤clipConstant η*dist (u n) (u 0) :=
      clippedNext_trace_lipschitz P hη (f 0) (f n)
    rw [u0,dist_zero_right] at step
    have bnd := step.trans (mul_le_mul small ih (norm_nonneg _) (by norm_num))
    have tri := dist_triangle (u (n+1)) (u 1) 0
    rw [dist_zero_right,dist_zero_right,u1] at tri
    linarith only [tri,bnd]

theorem clippedIteration_energy (P : BackgroundScale) {η : ℝ} (hη : 0<η)
    (small : clipConstant η≤1/2) (seed : seedError P≤1/2) (n : ℕ) :
    let f := clippedIteration P η n
    let V := ∫ _ : Resolved,(1:ℝ) ∂metricMeasure P
    (∫ x,hessianEnergy P f x ∂metricMeasure P)≤64*(seedError P)^2*V ∧
      η^2*(metricMeasure P).real {x | η^2≤hessianEnergy P f x}≤64*(seedError P)^2*V := by
  let μ := metricMeasure P
  letI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  let f := clippedIteration P η n
  have identity (v : KummerFunction) : (∫ x,hessianEnergy P v x ∂μ)=‖traceL2 P v‖^2 := by
    have h := traceL2_dist_sq P (iteratedPotential P 0) v
    simp_rw [traceL2_zero,dist_zero_right,fun x => (zero_potential_coefficients P x).1,sub_zero] at h
    exact (integral_hessianEnergy P v).trans h.symm
  have bd := (first_energy_and_second_forcing P seed).1
  change (∫ x,hessianEnergy P (iteratedPotential P 1) x ∂μ)≤_ at bd
  rw [identity] at bd
  have q := pow_le_pow_left₀ (norm_nonneg _) (clippedIteration_norm P hη small n) 2
  change ‖traceL2 P f‖^2≤_ at q
  rw [mul_pow] at q
  have en : (∫ x,hessianEnergy P f x ∂μ)≤64*(seedError P)^2*(∫ _ : Resolved,(1:ℝ) ∂μ) := by
    rw [identity]; linarith only [q,bd]
  have hi : Integrable (hessianEnergy P f) μ :=
    (((mongeLinear_smooth P f.contMDiff).continuous.pow 2).sub
      (continuous_const.mul (mongeDensity_smooth P f.contMDiff 0).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact ⟨en,(mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (hessianEnergy_nonneg P f.contMDiff)) hi (η^2)).trans en⟩

end Ricci5.Kummer.RealGeometry
