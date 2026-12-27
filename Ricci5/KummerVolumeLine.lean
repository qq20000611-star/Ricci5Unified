import Ricci5.KummerActualDensityRatio
import Ricci5.KummerDensityAffine

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Integrating the exact density law against the actual Riemannian
measure. The reciprocal density recovers a fixed reference mass, so
the volume is affine in the fourth power of the scale at fixed cutoff. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

def actualVolume (P : BackgroundScale) : ℝ := ∫ _ : Resolved, (1:ℝ) ∂metricMeasure P
def referenceMass (P : BackgroundScale) : ℝ := ∫ x, (P.relativeDensity x)⁻¹ ∂metricMeasure P

theorem actualVolume_positive (P : BackgroundScale) : 0 < actualVolume P := by
  let _ : (metricMeasure P).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
  let _ : IsFiniteMeasure (metricMeasure P) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved) (smoothMetric P)
  exact (show Continuous (fun _ : Resolved => (1:ℝ)) from continuous_const)
    |>.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun _ => zero_le_one) (x:=bolt 0 Hopf.north) one_ne_zero

theorem referenceMass_positive (P : BackgroundScale) : 0 < referenceMass P := by
  let _ : (metricMeasure P).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
  let _ : IsFiniteMeasure (metricMeasure P) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved) (smoothMetric P)
  exact (reciprocal_smooth P).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun x => (inv_pos.mpr (P.relativeDensity_positive x)).le)
    (inv_pos.mpr (P.relativeDensity_positive (bolt 0 Hopf.north))).ne'

theorem referenceMass_eq (P Q : BackgroundScale) : referenceMass Q = referenceMass P := by
  unfold referenceMass
  rw [integral_density_change P Q]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (Q.relativeDensity_positive x).ne',one_mul]

theorem volume_same_cut (P Q : BackgroundScale) (h : Q.S = P.S) :
    actualVolume Q = referenceMass P + (Q.a/P.a)^4 * (actualVolume P - referenceMass P) := by
  let _ : IsFiniteMeasure (metricMeasure P) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved) (smoothMetric P)
  have hi : Integrable (fun x => (P.relativeDensity x)⁻¹) (metricMeasure P) :=
    (reciprocal_smooth P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => 1 - (P.relativeDensity x)⁻¹) (metricMeasure P) :=
    (integrable_const (1:ℝ)).sub hi
  unfold actualVolume referenceMass
  rw [integral_density_change P Q, ← integral_sub (integrable_const _) hi,
    ← integral_const_mul, ← integral_add hi (hj.const_mul _)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [density_affine P Q h x, mul_one, add_div, one_div, mul_div_assoc, sub_div,
    div_self (P.relativeDensity_positive x).ne', one_div]

end Ricci5.Kummer.RealGeometry
