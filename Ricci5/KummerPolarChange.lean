import Ricci5.KummerPolarSum

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The global signed flux is exactly the sum of the 48 angular flux integrals. -/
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


open Hopf Metric EHBolt Ricci5.EguchiHanson

variable {M : IndependentMarking} {k A R : ℝ}

theorem flux_partition (h : M.ShiftRegion k A R) (β : SmoothPotentialTriple) (y : Resolved) :
    M.tripleFlux (shiftedCut k A R) β y =
      ∑ b, (corePatch b (M.tip b).scale.S).indicator (M.tripleFlux (shiftedCut k A R) β) y := by
  by_cases he : M.tripleFlux (shiftedCut k A R) β y = 0
  · simp [Set.indicator,he]
  obtain ⟨b,side,x,hx,hs,_⟩ := h.2.2 β y he
  have hy : y ∈ corePatch b (M.tip b).scale.S := hx ▸ (cap_in_patch b side x _).mpr hs
  rw [Finset.sum_eq_single b,indicator_of_mem hy]
  · intro c _ ne
    exact indicator_of_notMem (fun hh => ne (patch_separate hh hy)) _
  · simp

theorem shifted_change (h : M.ShiftRegion k A R) (β : SmoothPotentialTriple) :
    M.shiftedFlux k A R β = ∫ i, M.capFlux β k A R i ∂M.radialSum := by
  have hj := cut_integrable h β
  have hi : Integrable (M.tripleFlux (shiftedCut k A R) β) flatMeasure :=
    integrable_finsetSum _ (fun j _ => hj j)
  rw [(flux_radial_sum h β).2,shiftedFlux]
  conv_lhs => arg 2; rw [show M.tripleFlux (shiftedCut k A R) β = _ from funext (flux_partition h β)]
  rw [integral_finsetSum _ (fun b _ => hi.indicator (patch_meas b _))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_indicator (patch_meas b _)]
  unfold tripleFlux
  exact integral_finsetSum _ (fun j _ => (hj j).restrict)

structure EulerEnergyTests (M : IndependentMarking) (β : SmoothPotentialTriple) (A : ℝ) : Prop where
  angular : ∀ᵐ i ∂M.radialSum, linkAdmissible (M.tipPull β i)
  costInt : Integrable (M.capCost β A) M.radialSum
  energy : (∫ i, M.capCost β A i ∂M.radialSum) ≤ M.weightedTotal A β

theorem EulerEnergyTests.comparison {β : SmoothPotentialTriple}
    (e : M.EulerEnergyTests β A) (h : M.ShiftRegion k A R) : M.EulerComparison β k A R :=
  ⟨e.angular,e.costInt,shifted_change h β,e.energy⟩

end Ricci5.Kummer.Forms.IndependentMarking
