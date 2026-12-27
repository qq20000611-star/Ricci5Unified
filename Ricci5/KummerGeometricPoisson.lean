import Ricci5.KummerBundledMetric
import Ricci5.KummerDeterminantSource
import DifferentialGeometry.Analysis.Elliptic.Poisson

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The smooth mean-zero Poisson problem on the actual resolved Kummer K3,
for every fixed admissible background scale. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open DifferentialGeometry DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem existsUnique_poisson (P : BackgroundScale) (q : C^∞⟮realModel, Resolved; ℝ⟯)
    (hq : (∫ x, q x ∂(riemannianVolumeMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)))=0) :
    ∃! u : C^∞⟮realModel, Resolved; ℝ⟯,
      (∫ x, u x ∂(riemannianVolumeMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)))=0 ∧
        ∀ x, ΔG (smoothMetric P) u x=q x := by
  letI : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩
  exact Analysis.Laplacian.existsUnique_meanZero_smooth_poisson (I:=realModel) (smoothMetric P) q hq

/-- Unique smooth solution for the determinant defect, with the compatibility
constant fixed by the volume of the actual Kummer metric. -/
theorem existsUnique_determinantCorrection (P : BackgroundScale) :
    let μ := riemannianVolumeMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
    ∃! u : C^∞⟮realModel, Resolved; ℝ⟯,
      (∫ x, u x ∂μ)=0 ∧ ∀ x, ΔG (smoothMetric P) u x =
        4*(massConstant P μ*(P.relativeDensity x)⁻¹-1) := by
  let μ := riemannianVolumeMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
  letI : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
  letI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved) (smoothMetric P)
  let q : C^∞⟮realModel, Resolved; ℝ⟯ := ⟨determinantSource P μ,determinantSource_smooth P μ⟩
  exact existsUnique_poisson P q (determinantSource_mean P μ)

end Ricci5.Kummer.RealGeometry
