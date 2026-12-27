import Ricci5.KummerOrbitModeCriterion
import Ricci5.KummerOrbitMetricNormalize
import Ricci5.KummerOrbitLocalSymbol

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
local instance instOrbitB1DilationTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! Constant homotheties of a positive orthogonal triple. -/
open QuatCalc
namespace Length
variable {B : ChartTriple} {l : ℝ}

/-- A change of length unit acts by the square on a covariant two-form. -/
def expand (l : ℝ) (B : ChartTriple) : ChartTriple := l^2 • B

theorem unit (h : UnitWedge B) (hl : 0 < l) : UnitWedge (expand l B) := by
  have hp := h.pos
  refine ⟨?_,?_,?_⟩
  · change 0 < formPf (l^2 • B 0)
    rw [pf_homogeneous]
    positivity
  · intro i
    change formPf (l^2 • B i) = formPf (l^2 • B 0)
    rw [pf_homogeneous,pf_homogeneous,h.equal]
  · intro i j hij
    change formPfCross (l^2 • B i) (l^2 • B j) = 0
    rw [cross_scale,h.orth i j hij,mul_zero,mul_zero]

def dilation (l : ℝ) : C2 →L[ℝ] C2 := l • ContinuousLinearMap.id ℝ C2

theorem pull (l : ℝ) (B : ChartTriple) (i : Fin 3) (v w : C2) :
    expand l B i ![v,w] = B i ![dilation l v,dilation l w] := by
  change (l^2 • B i) ![v,w] = B i ![l • v,l • w]
  rw [ContinuousAlternatingMap.smul_apply, ←twoEvaluation_apply, ←twoEvaluation_apply,
    map_smul,map_smul,LinearMap.smul_apply,smul_smul,←sq]

theorem sign (h : UnitWedge B) (hl : 0 < l) : wedgeSign (expand l B) = wedgeSign B :=
  (unit h hl).sign_pull h (D:=dilation l) (pull l B)

theorem metric (h : UnitWedge B) (hl : 0 < l) (v w : C2) :
    tripleMetric (expand l B) v w = l^2 * tripleMetric B v w := by
  rw [(unit h hl).pull h (D:=dilation l) (pull l B)]
  change tripleMetric B (l • v) (l • w) = _
  rw [map_smul,map_smul,LinearMap.smul_apply,smul_smul,←sq,smul_eq_mul]

theorem operator (h : UnitWedge B) (hl : 0 < l) (i : Fin 3) :
    quatField (expand l B) i = quatField B i := by
  apply LinearMap.ext
  intro v
  rw [(unit h hl).quatField_eq,h.quatField_eq]
  have e := (unit h hl).quat_pull h (T:=dilation l) (pull l B) i v
  change l • _ = h.quat i (l • v) at e
  rw [map_smul] at e
  exact smul_right_injective C2 hl.ne' e

end Length

end Ricci5.Kummer.Forms.IndependentMarking
