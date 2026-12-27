import Ricci5.KummerShiftSlice
import Ricci5.KummerShiftAbsorb

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A fixed family of 48 radial intervals. Each slice uses the actual north-chart pullback, with no arbitrary choice of sign or comparison family. -/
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

abbrev RadialIndex := (Tip × Fin 3) × ℝ

def tipLength (M : IndependentMarking) (i : RadialIndex) := (M.tip i.1.1).scale.a
def regularRadii (M : IndependentMarking) : Set RadialIndex :=
  {i | M.tipLength i < i.2 ∧ i.2^4 - (M.tipLength i)^4 < (M.tip i.1.1).scale.S^2}

theorem radii_measurable (M : IndependentMarking) : MeasurableSet M.regularRadii := by
  have ma : Measurable M.tipLength :=
    (measurable_of_countable (fun l : Tip => (M.tip l).scale.a)).comp
      (measurable_fst.comp measurable_fst)
  have ms : Measurable (fun i : RadialIndex => (M.tip i.1.1).scale.S) :=
    (measurable_of_countable (fun l : Tip => (M.tip l).scale.S)).comp
      (measurable_fst.comp measurable_fst)
  exact (measurableSet_lt ma measurable_snd).inter (measurableSet_lt
    ((measurable_snd.pow_const 4).sub (ma.pow_const 4)) (ms.pow_const 2))

def radialSum (M : IndependentMarking) : Measure RadialIndex :=
  (Measure.count.prod volume).restrict M.regularRadii

def tipPull (M : IndependentMarking) (β : SmoothPotentialTriple) (i : RadialIndex) :=
  linkPull (M.tipLength i) i.2 (.cap i.1.1 false) (β.val i.1.2)

def capFlux (M : IndependentMarking) (β : SmoothPotentialTriple) (k A R : ℝ) (i : RadialIndex) :=
  Link.integral (M.eulerFluxDensity k A R (M.tipLength i) i.2 i.1.1 false (β.val i.1.2))

def capCost (M : IndependentMarking) (β : SmoothPotentialTriple) (A : ℝ) (i : RadialIndex) :=
  Link.Mode.power (A^4-(M.tipLength i)^4) i.2 *
    Link.integral (Link.Mode.tangential (M.tipLength i) i.2 (M.tipPull β i))

theorem capFlux_ae {M : IndependentMarking} {k A R : ℝ} (h : M.ShiftRegion k A R)
    (β : SmoothPotentialTriple) :
    M.capFlux β k A R =ᵐ[M.radialSum]
      trimIntegrand M.tipLength Prod.snd (fun _ => -1) (M.tipPull β) A (clipLevel k R) := by
  filter_upwards [ae_restrict_mem M.radii_measurable] with i hi
  have e := M.eulerFlux_integral (M.tip i.1.1).scale (h.2.1 i.1.1).1 hi.1 hi.2
    h.1 i.1.1 false (β.property i.1.2)
  rw [neg_mul] at e
  unfold trimIntegrand
  rw [neg_one_mul]
  exact e

structure EulerTests (M : IndependentMarking) (β : SmoothPotentialTriple) (k A R : ℝ) : Prop where
  angular : ∀ᵐ i ∂M.radialSum, linkAdmissible (M.tipPull β i)
  fluxInt : Integrable (M.capFlux β k A R) M.radialSum
  costInt : Integrable (M.capCost β A) M.radialSum
  change : M.shiftedFlux k A R β = ∫ i, M.capFlux β k A R i ∂M.radialSum
  energy : (∫ i, M.capCost β A i ∂M.radialSum) ≤ M.weightedTotal A β

theorem actual_link_representation {M : IndependentMarking} {k A R : ℝ}
    (h : M.ShiftRegion k A R) {β : SmoothPotentialTriple} (e : M.EulerTests β k A R) :
    M.HasLinkRepresentation β k A R := by
  have eq := capFlux_ae h β
  refine ⟨RadialIndex,inferInstance,M.radialSum,M.tipLength,Prod.snd,fun _ => -1,M.tipPull β,
    ?_, e.fluxInt.congr eq,e.costInt,e.change.trans (integral_congr_ae eq),e.energy⟩
  filter_upwards [e.angular,ae_restrict_mem M.radii_measurable] with i hi hr
  exact ⟨(M.tip i.1.1).scale.ha,(h.2.1 i.1.1).1,hr.1,by norm_num,hi⟩

end Ricci5.Kummer.Forms.IndependentMarking
