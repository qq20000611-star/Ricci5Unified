import Ricci5.KummerMarkedMetric
import Ricci5.KummerTipMass
import Ricci5.KummerPeriodDensityJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual mass for independent exceptional areas. Each tip
contributes a strictly positive loss times a scalar quadratic polynomial.
There are no cross terms between distinct exceptional components. -/
noncomputable section
open Bundle Manifold MeasureTheory Metric Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open DifferentialGeometry.Integral.Measure Concentration

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

def markedMeasure (P : BackgroundScale) (u : Tip → ℝ) : Measure Resolved :=
  riemannianVolumeMeasure (I:=realModel) (M:=Resolved) (markedMetric P u)

def markedVolume (P : BackgroundScale) (u : Tip → ℝ) :=
  ∫ _ : Resolved, (1:ℝ) ∂markedMeasure P u

theorem markedVolume_pos (P : BackgroundScale) (u : Tip → ℝ) :
    0 < markedVolume P u := by
  let _ : (markedMeasure P u).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I:=realModel) (M:=Resolved) (markedMetric P u)
  let _ : IsFiniteMeasure (markedMeasure P u) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved)
      (markedMetric P u)
  exact (show Continuous (fun _ : Resolved => (1:ℝ)) from continuous_const)
    |>.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun _ => zero_le_one)
      (x:=bolt 0 Hopf.north) one_ne_zero

theorem marked_param_mem {u : Tip → ℝ} (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/2))
    (b : Tip) : u b ∈ closedBall (0:ℝ) (Real.pi/2) := by
  rw [mem_closedBall,dist_zero_right] at hu ⊢
  exact (norm_le_pi_norm u b).trans hu

theorem marked_density_ratio {P : BackgroundScale} (sm : SmallScale P capScaleThreshold)
    {u : Tip → ℝ} (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/2)) (y : Resolved) :
    riemannianVolumeDensity (smoothMetric P) (markedMetric P u) y =
      (P.relativeDensity y)⁻¹ - ∑ b, (1 + u b/Real.pi)^2 * tipLoss P b y := by
  rw [markedMetric,smoothChosenMetric_density,markedScale,
    period_density_polynomial sm (marked_param_mem hu _) y]
  have pos := P.relativeDensity_positive y
  simp only [tipLoss,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  field_simp
  ring

theorem marked_volume_eq {P : BackgroundScale} (sm : SmallScale P capScaleThreshold)
    {u : Tip → ℝ} (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/2)) :
    markedVolume P u = referenceMass P - ∑ b, (1 + u b/Real.pi)^2 * tipMass P b := by
  let _ : IsFiniteMeasure (metricMeasure P) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=realModel) (M:=Resolved)
      (smoothMetric P)
  have hi : Integrable (fun y => (P.relativeDensity y)⁻¹) (metricMeasure P) :=
    (reciprocal_smooth P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj (b : Tip) : Integrable (fun y => (1 + u b/Real.pi)^2 * tipLoss P b y)
      (metricMeasure P) := (tipLoss_integrable P b).const_mul _
  rw [markedVolume,markedMeasure,integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul
    (smoothMetric P) (markedMetric P u)]
  simp only [marked_density_ratio sm hu,smul_eq_mul,mul_one]
  rw [integral_sub hi (integrable_finsetSum _ (fun b _ => hj b)),
    integral_finsetSum _ (fun b _ => hj b)]
  simp only [integral_const_mul,tipMass,referenceMass]

theorem marked_volume_smooth {P : BackgroundScale} (sm : SmallScale P capScaleThreshold) :
    ContDiffOn ℝ (⊤ : ℕ∞) (markedVolume P) (ball (0 : Tip → ℝ) (Real.pi/2)) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun u : Tip → ℝ =>
      referenceMass P - ∑ b, (1 + u b/Real.pi)^2 * tipMass P b) := by fun_prop
  exact h.contDiffOn.congr fun _ hu => marked_volume_eq sm (ball_subset_closedBall hu)

end Ricci5.Kummer.RealGeometry
