import Ricci5.KummerPolarExterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A jointly measurable weighted tangential density, extended by zero off the regular polar chart. -/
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


open Ricci5.EguchiHanson EHBolt

def polarCost (P : BackgroundScale) (b : Tip) (w : RealCovector) (A : ℝ) (z : ℝ × Link.Angle) :=
  Link.Mode.power (A^4-P.a^4) z.1 *
    Link.Mode.tangential P.a z.1 (linkPull P.a z.1 (.cap b false) w) z.2

theorem measured_cost (P : BackgroundScale) (b : Tip) {w : RealCovector} (hw : SmoothCovector w)
    (A : ℝ) : Measurable ((regularBox P).indicator (polarCost P b w A)) := by
  classical
  let e (j : Fin 3) (z : ℝ × Link.Angle) :=
    Link.exterior (linkPull P.a z.1 (.cap b false) w) j z.2
  let d (j : Fin 3) := (regularBox P).indicator (e j)
  have h (j : Fin 3) : Measurable (d j) :=
    (exterior_joint P b hw j).measurable_piecewise continuousOn_const (regularBox_meas P)
  let g := fun z : ℝ × Link.Angle => Link.Mode.power (A^4-P.a^4) z.1 *
    ((2/z.1) * (((d 0 z ^ 2 + Real.sin z.2.1 ^ 2 * d 1 z ^ 2) / EguchiHanson.profile P.a z.1 +
    (d 2 z + Real.cos z.2.1 * d 1 z)^2) / Real.sin z.2.1))
  have mg : Measurable g := by
    unfold g Link.Mode.power EguchiHanson.profile
    fun_prop
  have eq : (regularBox P).indicator (polarCost P b w A) = (regularBox P).indicator g := by
    funext z
    by_cases hz : z ∈ regularBox P
    · simp only [indicator_of_mem hz,g,d,e,polarCost,Link.Mode.tangential]
    · rw [indicator_of_notMem hz,indicator_of_notMem hz]
  rw [eq]
  exact mg.indicator (regularBox_meas P)

theorem cost_slice (M : IndependentMarking) (β : SmoothPotentialTriple) (A : ℝ)
    (b : Tip) (j : Fin 3) (r : ℝ) :
    let P := (M.tip b).scale
    M.regularRadii.indicator (M.capCost β A) ((b,j),r) =
      ∫ z in Link.box, (regularBox P).indicator (polarCost P b (β.val j) A) (r,z) := by
  intro P
  by_cases h : r ∈ radiiCell P.a P.S
  · have hi : ((b,j),r) ∈ M.regularRadii := h
    rw [indicator_of_mem hi,capCost,Link.integral,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_regular_angle] with z hz
    exact (indicator_of_mem (show (r,z) ∈ regularBox P from ⟨h,hz⟩) (polarCost P b (β.val j) A)).symm
  · have hi : ((b,j),r) ∉ M.regularRadii := h
    rw [indicator_of_notMem hi]
    symm
    exact integral_eq_zero_of_ae (Eventually.of_forall fun z =>
      indicator_of_notMem (show (r,z) ∉ regularBox P from fun hz => h hz.1) _)

end Ricci5.Kummer.Forms.IndependentMarking
