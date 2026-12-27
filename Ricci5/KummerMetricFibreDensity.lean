import Ricci5.KummerReferenceVolume
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The positive density for the physical reference cap and an arbitrary smooth metric. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function MeasureTheory Topology
open scoped ContDiff Manifold ENNReal NNReal
namespace Ricci5.Kummer.MovingDisk
open RealGeometry DifferentialGeometry DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel _
private local instance : BorelSpace Resolved := ⟨rfl⟩
private local instance : MeasurableSpace Circle := borel _
private local instance : BorelSpace Circle := ⟨rfl⟩
private local instance (b : Tip) : MeasurableSpace (capOpen b) := borel _
private local instance (b : Tip) : BorelSpace (capOpen b) := ⟨rfl⟩
private local instance (b : Tip) : SigmaCompactSpace (capOpen b) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen realModel (capOpen b).isOpen)

private abbrev Cap (b : Tip) (a : Cut) := AxialTruncation b (fun _ => a) (smoothConstant a)
private local instance (b : Tip) (a : Cut) : MeasurableSpace (Cap b a) := borel _
private local instance (b : Tip) (a : Cut) : BorelSpace (Cap b a) := ⟨rfl⟩

theorem reference_volume_density (b : Tip) (a : Cut) (g : SmoothRiemannianMetric realModel (capOpen b))
    (k : SmoothRiemannianMetric (𝓡 1) Circle) (q : SmoothRiemannianMetric (𝓡∂ 5) (Cap b a)) :
    ∃ ρ : Cap b a → ℝ≥0, (∀ x, 0<ρ x) ∧ Continuous ρ ∧
        riemannianVolumeMeasure (I:=𝓡∂ 5) (M:=Cap b a) q =
        (referenceProductMeasure b a (riemannianVolumeMeasure (I:=𝓡 1) (M:=Circle) k) (diskVolume b a g)).withDensity
          (fun x => (ρ x : ℝ≥0∞)) := by
  let h := inducedCapMetric b (smoothConstant a) (g.prod k)
  let ρ (x : Cap b a) : ℝ≥0 := ⟨riemannianVolumeDensity h q x,(riemannianVolumeDensity_pos h q x).le⟩
  refine ⟨ρ,fun x => riemannianVolumeDensity_pos h q x,
    (riemannianVolumeDensity_contMDiff (I:=𝓡∂ 5) h q).continuous.subtype_mk _,?_⟩
  rw [riemannianVolumeMeasure_eq_withDensity h q,←product_cap_volume]
  congr 1
  funext x
  change ENNReal.ofReal ((ρ x : ℝ≥0) : ℝ) = (ρ x : ℝ≥0∞)
  exact ENNReal.ofReal_coe_nnreal

end Ricci5.Kummer.MovingDisk
