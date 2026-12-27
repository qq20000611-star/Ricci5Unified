import Ricci5.KummerGlobalWedgeIntegral
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Preservation of the total Kähler volume by every smooth potential
and identification of the only possible constant in the determinant equation. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open Forms DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem integral_mongeLinear (P : BackgroundScale) (f : KummerFunction) :
    (∫ x, mongeLinear P f x ∂metricMeasure P)=0 := by
  have h := DifferentialGeometry.Integral.DivergenceTheorem.laplacian_integral_eq_zero (smoothMetric P) f.contMDiff
  change (∫ x, ΔG (smoothMetric P) f x ∂metricMeasure P)=0 at h
  simp_rw [laplacian_eq_mongeLinear,integral_const_mul] at h
  linarith

theorem determinant_total_volume (P : BackgroundScale) (f : KummerFunction) (s t : ℝ) :
    (∫ x, mongeDensity P (fun y => t*f y) s x ∂metricMeasure P) =
      s^2*(∫ _ : Resolved, (1:ℝ) ∂metricMeasure P) := by
  letI : IsFiniteMeasure (metricMeasure P) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved) (smoothMetric P)
  have u := (mongeLinear_smooth P f.contMDiff).continuous.integrable_of_hasCompactSupport
    (μ:=metricMeasure P) (HasCompactSupport.of_compactSpace _)
  have v := (mongeDensity_smooth P f.contMDiff 0).continuous.integrable_of_hasCompactSupport
    (μ:=metricMeasure P) (HasCompactSupport.of_compactSpace _)
  have ab : Integrable (fun x => s^2+s*t*mongeLinear P f x) (metricMeasure P) := (integrable_const _).add (u.const_mul _)
  simp_rw [mongeDensity_polynomial P f.contMDiff]
  rw [integral_add ab (v.const_mul _),
    integral_add (integrable_const _) (u.const_mul _),integral_const_mul,integral_const_mul,
    integral_mongeLinear,integral_quadratic_density]
  simp [integral_const,smul_eq_mul,mul_comm]

theorem constant_of_determinant_solution (P : BackgroundScale) (f : KummerFunction) (c : ℝ)
    (h : ∀ x, mongeDensity P f 1 x=c*(P.relativeDensity x)⁻¹) :
    c=massConstant P (metricMeasure P) := by
  let μ := metricMeasure P
  letI : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
  letI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved) (smoothMetric P)
  have nz : (∫ x,(P.relativeDensity x)⁻¹ ∂μ)≠0 := by
    intro zero
    have hc := massConstant_pos P μ
    simp [massConstant,zero] at hc
  have mass := determinant_total_volume P f 1 1
  simp only [one_mul,one_pow] at mass
  simp_rw [h,integral_const_mul] at mass
  exact (eq_div_iff nz).mpr mass

end Ricci5.Kummer.RealGeometry
