import Ricci5.KummerShiftMeasurable

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Eliminate flux integrability as an additional requirement. The signed flux is controlled slice by slice by the energy. -/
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


open Ricci5.EguchiHanson

structure EulerComparison (M : IndependentMarking) (β : SmoothPotentialTriple) (k A R : ℝ) : Prop where
  angular : ∀ᵐ i ∂M.radialSum, linkAdmissible (M.tipPull β i)
  costInt : Integrable (M.capCost β A) M.radialSum
  change : M.shiftedFlux k A R β = ∫ i, M.capFlux β k A R i ∂M.radialSum
  energy : (∫ i, M.capCost β A i ∂M.radialSum) ≤ M.weightedTotal A β

theorem capFlux_bound_ae {M : IndependentMarking} {k A R : ℝ} (h : M.ShiftRegion k A R)
    {β : SmoothPotentialTriple} (ang : ∀ᵐ i ∂M.radialSum, linkAdmissible (M.tipPull β i)) :
    ∀ᵐ i ∂M.radialSum, ‖M.capFlux β k A R i‖ ≤ 3/4 * M.capCost β A i := by
  filter_upwards [ang,ae_restrict_mem M.radii_measurable] with i hi hr
  rw [Real.norm_eq_abs,capCost,←mul_assoc]
  exact M.eulerFlux_bound (M.tip i.1.1).scale (h.2.1 i.1.1).1 hr.1 hr.2 h.1
    i.1.1 false (β.property i.1.2) hi

theorem EulerComparison.representation {M : IndependentMarking} {k A R : ℝ}
    {β : SmoothPotentialTriple} (e : M.EulerComparison β k A R) (h : M.ShiftRegion k A R) :
    M.HasLinkRepresentation β k A R := by
  have m := (M.capFlux_measurable h.1 β).aestronglyMeasurable (μ := M.radialSum)
  have fi := (e.costInt.const_mul (3/4 : ℝ)).mono' m (capFlux_bound_ae h e.angular)
  exact actual_link_representation h ⟨e.angular,fi,e.costInt,e.change,e.energy⟩

end Ricci5.Kummer.Forms.IndependentMarking
