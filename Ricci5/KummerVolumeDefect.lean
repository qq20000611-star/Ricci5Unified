import Ricci5.KummerVolumeLine
import Ricci5.KummerDensityDefect
import Mathlib.Analysis.Calculus.Deriv.Slope

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The cutoff is antitone, and the interpolating annulus on each cap
contains a point with a strict density drop. The continuous reciprocal
density defect therefore has positive integral for the actual metric. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem relativeDensity_le_one (P : BackgroundScale) (y : Resolved) :
    P.relativeDensity y ≤ 1 := by
  have anti : Antitone Radial.cutoff := by
    intro x z hx
    exact sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_right hx 1)) 1
  have le (x : ℝ) : Radial.density P.a P.S x ≤ 1 := by
    rcases lt_or_ge x P.S with hx | hx
    · exact (Radial.inner_model P.a P.hS hx).2.le
    have hs := P.hS
    have hp := hs.trans_le hx
    rw [Radial.density]
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) anti.deriv_nonpos)
  rw [BackgroundScale.relativeDensity]
  apply add_le_of_nonpos_right
  exact Finset.sum_nonpos fun b _ => by split <;> [exact sub_nonpos.mpr (le _); exact le_rfl]

theorem actualVolume_lt_reference (P : BackgroundScale) :
    actualVolume P < referenceMass P := by
  let _ : (metricMeasure P).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
  let _ : IsFiniteMeasure (metricMeasure P) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved) (smoothMetric P)
  have hc := (reciprocal_smooth P).continuous
  obtain ⟨_,q,_,hq⟩ := P.density_nonconstant_on_cap 0
  have strict := (one_lt_inv₀ (P.relativeDensity_positive _)).mpr hq
  unfold actualVolume referenceMass
  rw [← sub_pos,← integral_sub (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
  exact (hc.sub continuous_const).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _)
    (fun y => sub_nonneg.mpr ((one_le_inv₀ (P.relativeDensity_positive y)).mpr
      (relativeDensity_le_one P y))) (x:=chartParam 0 false q) (sub_pos.mpr strict).ne'

end Ricci5.Kummer.RealGeometry
