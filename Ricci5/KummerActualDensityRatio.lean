import Ricci5.KummerGlobalWedgeIntegral
import Ricci5.KummerGramCoefficients
import Ricci5.KummerDistinguishedFrames
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The Riemannian volume ratio of two cut backgrounds. A distinguished
chart active for the larger cutoff is active for both. Thus the two Gram
densities have the same holomorphic area coefficient, which cancels. -/
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem common_distinguished_frame (P Q : BackgroundScale) (y : Resolved) :
    ∃ (α : Resolved) (F : SurfaceFrame y), chartAt ComplexPlane α = F.chart ∧
      y ∈ F.index.active P.S ∧ y ∈ F.index.active Q.S := by
  have mono (i : ChartIndex) {s t : ℝ} (le : s ≤ t) : i.active t ⊆ i.active s := by
    cases i with
    | cap => exact Subset.rfl
    | window =>
      intro z hz b hb
      exact hz b ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_left le (by norm_num))⟩
  rcases le_total P.S Q.S with le | le
  · obtain ⟨α,F,h,ha⟩ := active_distinguished_frame Q y
    exact ⟨α,F,h,mono F.index le ha,ha⟩
  · obtain ⟨α,F,h,ha⟩ := active_distinguished_frame P y
    exact ⟨α,F,h,ha,mono F.index le ha⟩

theorem actual_density_ratio (P Q : BackgroundScale) (y : Resolved) :
    riemannianVolumeDensity (I:=realModel) (M:=Resolved) (smoothMetric P) (smoothMetric Q) y =
      Q.relativeDensity y / P.relativeDensity y := by
  obtain ⟨α,F,hc,hp,hq⟩ := common_distinguished_frame P Q y
  have hs : y ∈ (chartAt ComplexPlane α).source := hc.symm ▸ F.in_source
  have dp := P.determinant_relative_to_area F.index F.parameter (F.at_point.symm ▸ hp)
  have dq := Q.determinant_relative_to_area F.index F.parameter (F.at_point.symm ▸ hq)
  rw [F.at_point] at dp dq
  have hn : Complex.normSq F.index.areaCoefficient ≠ 0 := by
    intro h
    have pos := Wirtinger.chart_hessian_det_pos P F.index F.parameter
    rw [dp,h,mul_zero] at pos
    exact lt_irrefl _ pos
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ α hs,
    active_volume_density Q F hc hq, active_volume_density P F hc hp, dq, dp,
    mul_div_mul_right _ _ hn]

theorem integral_density_change (P Q : BackgroundScale) (f : Resolved → ℝ) :
    (∫ x, f x ∂metricMeasure Q) =
      ∫ x, Q.relativeDensity x / P.relativeDensity x * f x ∂metricMeasure P := by
  simpa only [actual_density_ratio, smul_eq_mul] using
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul
      (I:=realModel) (M:=Resolved) (smoothMetric P) (smoothMetric Q) f

end Ricci5.Kummer.RealGeometry
