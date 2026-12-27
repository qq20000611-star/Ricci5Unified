import Ricci5.KummerPolarIntegral

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Integrability of the signed flux on the product of 48 radial intervals. -/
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

theorem cut_integrable (h : M.ShiftRegion k A R) (β : SmoothPotentialTriple) (j : Fin 3) :
    Integrable (M.cutEnergyFlux (shiftedCut k A R) (β.val j)) flatMeasure :=
  (M.cutFlux_continuous h.1 (β.property j)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem flux_one_patch (h : M.ShiftRegion k A R) (β : SmoothPotentialTriple)
    (b : Tip) (j : Fin 3) :
    Integrable (fun r => M.regularRadii.indicator (M.capFlux β k A R) ((b,j),r)) volume ∧
    (∫ r, M.regularRadii.indicator (M.capFlux β k A R) ((b,j),r)) =
      ∫ y in corePatch b (M.tip b).scale.S,
        M.cutEnergyFlux (shiftedCut k A R) (β.val j) y ∂flatMeasure := by
  let P := (M.tip b).scale
  let F := M.cutEnergyFlux (shiftedCut k A R) (β.val j)
  obtain ⟨hi,he⟩ := patch_integral P b (cut_integrable h β j)
  have e : (fun r => M.regularRadii.indicator (M.capFlux β k A R) ((b,j),r)) =
      (radiiCell P.a P.S).indicator (fun r => 1/2 * polarSlice P.a (F ∘ northInv b) r) := by
    funext r
    by_cases hr : r ∈ radiiCell P.a P.S
    · have hh : ((b,j),r) ∈ M.regularRadii := hr
      rw [indicator_of_mem hh,indicator_of_mem hr]
      exact patch_slice M β k A R b j hr
    · have hh : ((b,j),r) ∉ M.regularRadii := hr
      rw [indicator_of_notMem hh,indicator_of_notMem hr]
  rw [e,integrable_indicator_iff (radial_cell_meas _ _),
    integral_indicator (radial_cell_meas _ _),integral_const_mul]
  exact ⟨hi.const_mul _,he.symm⟩

theorem flux_radial_sum (h : M.ShiftRegion k A R) (β : SmoothPotentialTriple) :
    Integrable (M.capFlux β k A R) M.radialSum ∧
    (∫ i, M.capFlux β k A R i ∂M.radialSum) =
      ∑ b, ∑ j, ∫ y in corePatch b (M.tip b).scale.S,
        M.cutEnergyFlux (shiftedCut k A R) (β.val j) y ∂flatMeasure := by
  let f := M.regularRadii.indicator (M.capFlux β k A R)
  have hm : Measurable f := (M.capFlux_measurable h.1 β).indicator M.radii_measurable
  have hi : Integrable f (Measure.count.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,Integrable.of_finite⟩
    exact Eventually.of_forall (fun i => (flux_one_patch h β i.1 i.2).1)
  refine ⟨(integrable_indicator_iff M.radii_measurable).mp hi,?_⟩
  unfold radialSum
  rw [← integral_indicator M.radii_measurable,integral_prod f hi,integral_count,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => (flux_one_patch h β b j).2

end Ricci5.Kummer.Forms.IndependentMarking
