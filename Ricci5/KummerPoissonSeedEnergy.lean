import Ricci5.KummerSeedDensityBounds
import Ricci5.KummerIntegratedHessianEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Scale-uniform L¹ bounds on the nonlinear error and on the source of
the second genuine Poisson solve on the compact Kummer surface. -/
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open Forms Variational DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem first_iterate_linear (P : BackgroundScale) (y : Resolved) :
    mongeLinear P (iteratedPotential P 1) y=scalarSeed P (metricMeasure P) y := by
  have z (x : Resolved) : mongeDensity P (iteratedPotential P 0) 0 x=0 := by
    change mongeDensity P (fun _ : Resolved => (0:ℝ)) 0 x=0
    have eqn := mongeDensity_polynomial P (f:=fun _ : Resolved => (0:ℝ)) contMDiff_const 0 0 x
    simpa only [mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero] using eqn
  change mongeLinear P (nextPotential P (iteratedPotential P 0)) y=_
  rw [next_preserves_mass,z,add_zero]; rfl

theorem second_linear_difference (P : BackgroundScale) (x : Resolved) :
    mongeLinear P (iteratedPotential P 2) x-mongeLinear P (iteratedPotential P 1) x=
      -mongeDensity P (iteratedPotential P 1) 0 x := by
  change mongeLinear P (nextPotential P (iteratedPotential P 1)) x-_=_
  rw [next_preserves_mass,first_iterate_linear,scalarSeed]
  ring

theorem first_energy_and_second_forcing (P : BackgroundScale) (small : seedError P≤1/2) :
    let f := iteratedPotential P 1
    let g := iteratedPotential P 2
    let V := ∫ _ : Resolved,(1:ℝ) ∂metricMeasure P
    (∫ x,hessianEnergy P f x ∂metricMeasure P)≤16*(seedError P)^2*V ∧
    (∫ x,|mongeLinear P g x-mongeLinear P f x| ∂metricMeasure P)≤8*(seedError P)^2*V := by
  let μ := metricMeasure P
  letI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  letI : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  let f := iteratedPotential P 1
  let e := seedError P
  let V := ∫ _ : Resolved,(1:ℝ) ∂μ
  have it {v : Resolved → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : Integrable (fun x => (mongeLinear P f x)^2) μ := it ((mongeLinear_smooth P f.contMDiff).continuous.pow 2)
  have hq := it (mongeDensity_smooth P f.contMDiff 0).continuous
  have he : Integrable (hessianEnergy P f) μ := hl.sub (hq.const_mul 2)
  have tr (x : Resolved) : (mongeLinear P f x)^2≤16*e^2*1 := by
    have b := scalarSeed_amplitude P μ small x
    change |scalarSeed P (metricMeasure P) x|≤4*e at b
    rw [←first_iterate_linear P x] at b
    calc
      _ = |mongeLinear P f x|^2 := (sq_abs _).symm
      _ ≤ (4*e)^2 := pow_le_pow_left₀ (abs_nonneg _) b 2
      _ = _ := by ring
  have E : (∫ x,hessianEnergy P f x ∂μ)≤16*e^2*V := by
    rw [show (∫ x,hessianEnergy P f x ∂μ)=_ from integral_hessianEnergy P f]
    calc
      _ ≤ ∫ _ : Resolved,16*e^2*1 ∂μ := integral_mono hl ((integrable_const (1:ℝ)).const_mul _) tr
      _ = _ := integral_const_mul ..
  refine ⟨E,?_⟩
  have bd : (∫ x,2*|mongeDensity P f 0 x| ∂μ)≤∫ x,hessianEnergy P f x ∂μ :=
    integral_mono (hq.abs.const_mul _) he (quadratic_le_hessianEnergy P f.contMDiff)
  rw [integral_const_mul] at bd
  simp_rw [second_linear_difference,abs_neg]
  change (∫ x,|mongeDensity P f 0 x| ∂μ)≤8*e^2*V
  linarith only [bd,E]

end Ricci5.Kummer.RealGeometry
