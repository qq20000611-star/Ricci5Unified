import Ricci5.KummerAdditivePhysical
import Ricci5.KummerPrescribedLie

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual Lie correction at independent periods. Although
the common homothety cancels out of the connection, it is present
in the rate and the raised field. The cut metric has a Ricci term. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


open LocalMetric.OrthogonalSlice (fibreRicci)

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {m ν α δ : ℝ} {u h : Tip → ℝ}

def additiveShift (m : ℝ) (u : Tip → ℝ) (w : WeightedC2 P p ν α δ) (y : Resolved) : E → E :=
  raisedOne (additiveCharts m P p u y) (chartGauge w y)

def additiveHorizontal (m : ℝ) (u h : Tip → ℝ) (w : WeightedC2 P p ν α δ)
    (y : Resolved) : SecondOrder.MetricField :=
  tipMetricRate P p (additiveFactor m P) (additiveScales m P) u h y -
    raisedLie (additiveCharts m P p u y) (chartGauge w y)

theorem additive_horizontal_components (hm : 0 < m) (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hits : ∀ t, additiveScales m P u t ∈ ball (1:ℝ) (1/2))
    (h : Tip → ℝ) (w : WeightedC2 P p ν α δ)
    (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) (i j : Fin 4) :
    additiveHorizontal m u h w y x i j =
      tipMetricRate P p (additiveFactor m P) (additiveScales m P) u h y x i j -
      (gradOne (tipwisePath P p (additiveScales m P u) y) (chartGauge w y) x i j +
       gradOne (tipwisePath P p (additiveScales m P u) y) (chartGauge w y) x j i) := by
  have rg : LocalMetric.RegularAt (tipwisePath P p (additiveScales m P u) y) x :=
    areaPath_regular_at sm valid le (hits (tipAt y)) y x hx
  have hc := additiveFactor_pos hm P u
  have lie := raisedLie_eq (u:=chartGauge w y) (regular_smul rg hc)
    (contDiffAt_pi.mp (chartGauge_regular w y hx))
  unfold additiveHorizontal additiveCharts scaledCharts
  rw [Pi.sub_apply,lie,FibreScale.grad hc]
  rfl

set_option maxHeartbeats 2200000 in
theorem additive_horizontal_residual (hm : 0 < m) (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hits : ∀ t, additiveScales m P u t ∈ ball (1:ℝ) (1/2))
    (dc : DifferentiableAt ℝ (additiveFactor m P) u)
    (ds : DifferentiableAt ℝ (additiveScales m P) u)
    {w : WeightedC2 P p ν α δ} (eq : AdditiveGaugeEquation m u h w)
    (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) (j : I) :
    bianchi (additiveCharts m P p u y) (additiveHorizontal m u h w y) x j =
      -∑ i, fibreRicci (additiveCharts m P p u y) x i j * additiveShift m u w y x i := by
  have rg : LocalMetric.RegularAt (tipwisePath P p (additiveScales m P u) y) x :=
    areaPath_regular_at sm valid le (hits (tipAt y)) y x hx
  have rate : EntryDiff (tipMetricRate P p (additiveFactor m P) (additiveScales m P) u h y) x := by
    intro i k
    have dg := (rg.smooth i k).differentiableAt (by norm_num)
    have dr := area_rate_regular sm (valid y) le (hits (tipAt y)) hx i k
    apply ((dg.const_mul (fderiv ℝ (additiveFactor m P) u h)).add
      ((dr.const_mul (fderiv ℝ (additiveScales m P) u h (tipAt y))).const_mul
        (additiveFactor m P u))).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact congrArg (fun M : Square => M i k) (tipMetricRate_eq sm valid le hits dc ds h y z hz)
  exact raised_residual (w:=chartGauge w y)
    (T:=tipMetricRate P p (additiveFactor m P) (additiveScales m P) u h y)
    (regular_smul rg (additiveFactor_pos hm P u))
    (contDiffAt_pi.mp (chartGauge_regular w y hx)) rate
    (additive_chart_equation eq (valid y) hx) j

end Ricci5.Kummer.RealGeometry
