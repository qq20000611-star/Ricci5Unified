import Ricci5.KummerOrbitPrescribed

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)



open Metric
def rect (p : C2) (r t : ℝ) : Set C2 := ball p.1 r ×ˢ ball p.2 t

theorem rect_meas (p : C2) (r t : ℝ) : MeasurableSet (rect p r t) :=
  measurableSet_ball.prod measurableSet_ball

theorem rect_same (p : C2) (r : ℝ) : rect p r r = ball p r := by
  ext z
  simp [rect,Prod.dist_eq,max_lt_iff]

def unitMass := windowHaar.real (ball (0:C2) 1)

theorem unitMass_pos : 0 < unitMass :=
  ENNReal.toReal_pos (measure_ball_pos windowHaar (0:C2) one_pos).ne'
    (measure_ball_lt_top.ne)

theorem rect_mass (p : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    windowHaar.real (rect p r t) = unitMass * (r*t)^2 := by
  let μ := (volume : Measure ℂ)
  have e := Measure.isAddLeftInvariant_eq_smul windowHaar (μ.prod μ)
  unfold unitMass Measure.real
  rw [←rect_same,e]
  simp only [rect,Measure.smul_apply,Measure.prod_prod,ENNReal.smul_def,smul_eq_mul]
  rw [Measure.addHaar_ball μ p.1 hr.le,Measure.addHaar_ball μ p.2 ht.le,
    Complex.finrank_real_complex]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),Prod.fst_zero,Prod.snd_zero]
  ring

theorem rect_volume {x : Resolved} (F : SurfaceFrame x) (p : C2) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) (sub : rect p r t ⊆ F.chart.target) :
    MeasurableSet (F.chart.symm '' rect p r t) ∧
    unitMass / 2 * (r*t)^2 ≤ flatMeasure.real (F.chart.symm '' rect p r t) := by
  let _ : Nonempty F.index.domain := ⟨F.parameter⟩
  have lo : 1/2 ≤ 2 * Complex.normSq F.index.areaCoefficient := by
    cases F.index with
    | window w => norm_num [ChartIndex.areaCoefficient]
    | cap b s => cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
  refine ⟨chart_image_measurable F.chart.symm (rect_meas _ _ _) sub,?_⟩
  change _ ≤ (flatMeasure (F.index.chart.symm '' rect p r t)).toReal
  rw [flat_chart_measure F.index (rect_meas _ _ _) sub,ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (Complex.normSq_nonneg _)]
  have eq := rect_mass p hr ht
  unfold Measure.real at eq
  rw [eq]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_right lo
    (mul_nonneg unitMass_pos.le (sq_nonneg (r*t)))]

end Ricci5.Kummer.Forms.IndependentMarking
