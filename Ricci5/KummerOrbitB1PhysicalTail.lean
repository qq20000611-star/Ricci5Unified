import Ricci5.KummerOrbitB1PhysicalGram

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
local instance instOrbitB1PhysicalTailTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! Tail integrals with physical weights, physical distance and the physical measure. -/
namespace Length
variable {P : BackgroundScale} {R l K : ℝ} {s : Labels → ModeSlice P R}
    {u : Labels} {n : ℕ}

def scaleRadius (l a : ℝ) (y : Resolved) := l * radiusAt a y

def tailMass (l : ℝ) (s : Labels → ModeSlice P R) (b : Tip) (j : Fin 3) (d : List Labels)
    (u : Labels) (E : TangentBases) (r : ℝ) :=
  ∫ y in tipTail b (r/l), scaleRadius l (R^8) y ^ 2 * labelSquare s b j d u y (E y) ∂measure l

theorem mass_eq (hl : 0 < l) (s : Labels → ModeSlice P R) (b : Tip) (j : Fin 3)
    (d : List Labels) (u : Labels) (E : TangentBases) (r : ℝ) :
    tailMass l s b j d u E r = l^2 * labelTailMass s b j d u (scaleBasis hl E) (r/l) := by
  rw [tailMass,measure,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ l^4),smul_eq_mul,labelTailMass,
    ←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [weightedLabelSquare,square_scale,scaleRadius]
  ring

def Tail (l a : ℝ) (s : Labels → ModeSlice P R) (u : Labels) (n : ℕ) (K : ℝ) : Prop :=
  ∀ (b : Tip) (j : Fin 3) (d : List Labels), ShortLabels d → d.length = n →
    ∀ E : TangentBases, isFrame l (s u) E → ∀ N : ℝ, 0 < N →
      Real.sqrt (tailMass l s b j d u E (N*a)) ≤ K * (a/N + a^2)

theorem tail (hl : 0 < l) (hk : 0 ≤ K) (h : TensorLabelTail s u n K) :
    Tail l (l*R^8) s u n (K * max 1 l⁻¹) := by
  intro b j d sh len E he N hp
  have pos := (s u).pos
  rw [mass_eq hl,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hl.le,
    show N*(l*R^8)/l = N*R^8 by field_simp]
  apply (mul_le_mul_of_nonneg_left (h b j d sh len _ ((frame_iff hl (s u) E).mp he) N hp) hl.le).trans
  rw [mul_left_comm l K,mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ hk
  rw [mul_add,mul_add]
  apply add_le_add
  · rw [←mul_div_assoc]
    exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · have e : l * (R^8)^2 = l⁻¹ * (l*R^8)^2 := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end Length

end Ricci5.Kummer.Forms.IndependentMarking
