import Ricci5.KummerOrbitB1PhysicalTail
import Ricci5.KummerOrbitB1ScaleJets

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


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instOrbitB1PhysicalRatesTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! The exponents in the mixed spatial and relative-parameter norms are independent
of the choice of length unit. -/
namespace Length
variable {l c C ε : ℝ} {a : ModeConstants c C}

def gluingWeight (l : ℝ) (i : GluingChart a ε) :=
  (l*i.z.a) ^ (117/32:ℝ) / scaleRadius l i.z.a i.z.y ^ (5/4:ℝ)

def modeWeight (l : ℝ) (i : ModePoint a ε) :=
  (l*i.1.z.a)^2 / scaleRadius l i.1.z.a i.1.z.y ^ 4

def innerWeight (l : ℝ) (i : EHChart a ε) := (l*i.g.z.a)^2

theorem gluingWeight_eq (hl : 0 < l) (i : GluingChart a ε) :
    i.wt = (l ^ (5/4:ℝ) / l ^ (117/32:ℝ)) * gluingWeight l i := by
  have hp := i.z.ha
  have hs := hp.trans_le (radius_lower hp i.z.y)
  rw [GluingChart.weight_formula,gluingWeight,scaleRadius,Real.mul_rpow hl.le hp.le,
    Real.mul_rpow hl.le hs.le]
  field_simp

theorem modeWeight_eq (hl : 0 < l) :
    modeWeight (a:=a) (ε:=ε) l = fun i => (l^2)⁻¹ * i.decay := by
  funext i
  have hp := i.1.z.ha
  have hs := hp.trans_le (radius_lower hp i.1.z.y)
  rw [modeWeight,scaleRadius,ModePoint.decay]
  field_simp

theorem innerWeight_eq (hl : 0 < l) (i : EHChart a ε) :
    i.amount = (l^2)⁻¹ * innerWeight l i := by
  rw [innerWeight,mul_pow,inv_mul_cancel_left₀ (pow_pos hl 2).ne']
  rfl

/-- In a frame measured in physical units the metric and the three Kähler forms
have unchanged components. The modes carry a factor of inverse length squared,
cancelled exactly by the normalization in the inner comparison. -/
structure PhysicalBounds (l : ℝ) (a : ModeConstants c C) (ε : ℝ) : Prop where
  triple : ∀ n k, MixedInteriorBounds (fun _ : GluingChart a ε => a.ball)
    (gluingWeight l) GluingChart.tripleError n k (1/4)
  metric : ∀ n k, MixedInteriorBounds (fun _ : GluingChart a ε => a.ball)
    (gluingWeight l) GluingChart.metricError n k (1/4)
  omega : ∀ n k, MixedInteriorBounds (fun _ : ModePoint a ε => a.ball) (modeWeight l)
    (fun i => (l^2)⁻¹ • i.read.omega) n k (1/4)
  tensor : ∀ n k, MixedInteriorBounds (fun _ : ModePoint a ε => a.ball) (modeWeight l)
    (fun i => (l^2)⁻¹ • i.read.tensor) n k (1/4)
  innerForm : ∀ n k, MixedInteriorBounds (fun _ : EHChart a ε => a.ball)
    (innerWeight l) EHChart.formGap n k (1/4)
  innerTensor : ∀ n k, MixedInteriorBounds (fun _ : EHChart a ε => a.ball)
    (innerWeight l) EHChart.tensorGap n k (1/4)
  innerRate : ∀ i : EHChart a ε,
    innerWeight l i ≤ (l*i.g.z.a)^2 + (l*i.g.z.a)^(77/32:ℝ)

theorem bounds (h : B1Uniform a ε) (hl : 0 < l) : PhysicalBounds l a ε := by
  have b : 0 ≤ l ^ (5/4:ℝ) / l ^ (117/32:ℝ) := by positivity
  have t : 0 ≤ (l^2)⁻¹ := by positivity
  refine ⟨fun n k => (h.triple n k).transport id b (fun i => (gluingWeight_eq hl i).le),
    fun n k => (h.metric n k).transport id b (fun i => (gluingWeight_eq hl i).le),?_,?_,
    fun n k => (h.innerForm n k).transport id t (fun i => (innerWeight_eq hl i).le),
    fun n k => (h.innerTensor n k).transport id t (fun i => (innerWeight_eq hl i).le),?_⟩
  · intro n k
    rw [modeWeight_eq hl]
    exact scale_read (h.omega n k) t
  · intro n k
    rw [modeWeight_eq hl]
    exact scale_read (h.tensor n k) t
  · intro i
    exact le_add_of_nonneg_right (Real.rpow_nonneg (mul_pos hl i.g.z.ha).le _)

end Length

end Ricci5.Kummer.Forms.IndependentMarking
