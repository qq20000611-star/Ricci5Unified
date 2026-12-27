import Ricci5.KummerMetricFibreDensity
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The positive density for the physical reference cap and an arbitrary smooth metric. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function MeasureTheory Topology
open scoped ContDiff Manifold ENNReal NNReal InnerProductSpace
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

theorem physical_fibre_average_pair (b : Tip) (a : Cut) (g : SmoothRiemannianMetric realModel (capOpen b))
    (k : SmoothRiemannianMetric (𝓡 1) Circle) (q : SmoothRiemannianMetric (𝓡∂ 5) (Cap b a)) :
    let μ := riemannianVolumeMeasure (I:=𝓡 1) (M:=Circle) k
    let ν := diskVolume b a g
    let σ := riemannianVolumeMeasure (I:=𝓡∂ 5) (M:=Cap b a) q
    let π := basePoint b (fun _ => a) (smoothConstant a)
    let hp : Measurable π := (basePoint_smooth b _ _).continuous.measurable
    ∃ ρ : Cap b a → ℝ≥0, (∀ x, 0<ρ x) ∧ Continuous ρ ∧
      ∀ (u : Lp ℝ 2 σ) (φ : Lp ℝ 2 (σ.map π)),
        ⟪Ricci5.FibreAverage.average σ hp u,φ⟫_ℝ =
          ∫ z, (∫ y, let x := (referenceProduct b a).symm (z,y)
            (ρ x:ℝ)*u x ∂ν)*φ z ∂μ := by
  intro μ ν σ π hp
  obtain ⟨ρ,pos,cont,vol⟩ := reference_volume_density b a g k q
  letI : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite (I:=𝓡 1) (M:=Circle) k
  letI : SFinite ν := diskVolume_sFinite b a g
  refine ⟨ρ,pos,cont,?_⟩
  change σ=(referenceProductMeasure b a μ ν).withDensity (fun x => (ρ x:ℝ≥0∞)) at vol
  rw [vol]
  exact product_average_pair b a μ ν ρ cont.measurable

end Ricci5.Kummer.MovingDisk
