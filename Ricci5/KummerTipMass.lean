import Ricci5.KummerTipChoice
import Ricci5.KummerVolumeDefect

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The volume defect splits into strictly positive contributions
from the individual tips. On the open exterior the defect vanishes,
so the choice of a tip there has no effect on the integral. -/
noncomputable section
open Bundle Manifold MeasureTheory Filter Topology
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

def tipLoss (P : BackgroundScale) (b : Tip) (y : Resolved) : ℝ :=
  if tipAt y = b then (P.relativeDensity y)⁻¹ - 1 else 0

def tipMass (P : BackgroundScale) (b : Tip) : ℝ :=
  ∫ y, tipLoss P b y ∂metricMeasure P

theorem tipLoss_continuous (P : BackgroundScale) (b : Tip) : Continuous (tipLoss P b) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  rcases tipAt_locally P y with near | ext
  · by_cases eq : tipAt y = b
    · have c : Continuous (fun z => (P.relativeDensity z)⁻¹ - 1) :=
        (reciprocal_smooth P).continuous.sub continuous_const
      apply c.continuousAt.congr_of_eventuallyEq
      filter_upwards [near] with z hz
      simp [tipLoss,hz,eq]
    · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [near] with z hz
      simp [tipLoss,hz,eq]
  · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(exterior_open _).mem_nhds ext] with z hz
    simp [tipLoss,P.relativeDensity_exterior hz]

theorem tipLoss_integrable (P : BackgroundScale) (b : Tip) :
    Integrable (tipLoss P b) (metricMeasure P) := by
  let _ : IsFiniteMeasure (metricMeasure P) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved) (smoothMetric P)
  exact (tipLoss_continuous P b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem tipLoss_nonneg (P : BackgroundScale) (b : Tip) (y : Resolved) : 0 ≤ tipLoss P b y := by
  unfold tipLoss
  split
  · exact sub_nonneg.mpr ((one_le_inv₀ (P.relativeDensity_positive y)).mpr (relativeDensity_le_one P y))
  · exact le_rfl

theorem tipMass_positive (P : BackgroundScale) (b : Tip) : 0 < tipMass P b := by
  let _ : (metricMeasure P).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I:=realModel) (M:=Resolved) (smoothMetric P)
  let _ : IsFiniteMeasure (metricMeasure P) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved) (smoothMetric P)
  obtain ⟨_,q,_,hq⟩ := P.density_nonconstant_on_cap b
  have strict := (one_lt_inv₀ (P.relativeDensity_positive _)).mpr hq
  unfold tipMass
  apply (tipLoss_continuous P b).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (tipLoss_nonneg P b) (x:=chartParam b false q)
  rw [tipLoss,tipAt_cap,ite_eq_left rfl]
  exact (sub_pos.mpr strict).ne'

theorem tipLoss_sum (P : BackgroundScale) (y : Resolved) :
    (∑ b, tipLoss P b y) = (P.relativeDensity y)⁻¹ - 1 := by
  simp [tipLoss]

theorem tipMass_sum (P : BackgroundScale) :
    (∑ b, tipMass P b) = referenceMass P - actualVolume P := by
  let _ : IsFiniteMeasure (metricMeasure P) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved) (smoothMetric P)
  have hi : Integrable (fun y => (P.relativeDensity y)⁻¹) (metricMeasure P) :=
    (reciprocal_smooth P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold tipMass referenceMass actualVolume
  rw [← integral_finsetSum _ (fun b _ => tipLoss_integrable P b),
    ← integral_sub hi (integrable_const _)]
  exact integral_congr_ae (Eventually.of_forall (tipLoss_sum P))

end Ricci5.Kummer.RealGeometry
