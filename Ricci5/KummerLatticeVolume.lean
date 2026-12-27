import Ricci5.KummerLocalCoordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Integration over the pullback of the half-open unit cube. -/
noncomputable section
open Set Metric MeasureTheory
namespace Ricci5.Kummer
open Hopf

def unitCell : Set Source := univ.pi (fun _ => Ioc (-(1/2):ℝ) (1/2))

theorem unitCell_measurable : MeasurableSet unitCell :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

theorem basis_preserves : MeasurePreserving basisWrap (volume.restrict unitCell) volume := by
  change MeasurePreserving _ ((Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ))).restrict _) _
  rw [unitCell,Measure.restrict_pi_pi]
  apply measurePreserving_pi
  intro i
  convert UnitAddCircle.measurePreserving_mk (-(1/2):ℝ) using 1
  norm_num

variable [flatShapeData : FlatShape]

def latticeCell : Set Source := toBasis ⁻¹' unitCell

theorem latticeCell_measurable : MeasurableSet latticeCell :=
  unitCell_measurable.preimage toBasis.continuous.measurable

theorem basis_volume : MeasurePreserving toBasis volume volume := by
  let f := toBasis.toLinearEquiv.toLinearMap
  have h : |LinearMap.det f| = 1 := flatShapeData.unimodular
  have d : f.det ≠ 0 := by
    intro e
    rw [e,abs_zero] at h
    exact zero_ne_one h
  refine ⟨toBasis.continuous.measurable,?_⟩
  change Measure.map f volume = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume d,abs_inv,h,inv_one,
    ENNReal.ofReal_one,one_smul]

theorem lattice_preserves : MeasurePreserving wrap (volume.restrict latticeCell) volume :=
  basis_preserves.comp (basis_volume.restrict_preimage unitCell_measurable)

theorem latticeCell_coord {v : Source} (hv : v ∈ latticeCell) (i : Fin 4) :
    ‖wrap v i‖ = |toBasis v i| := by
  change toBasis v ∈ unitCell at hv
  have hi := hv i (mem_univ i)
  exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by
    change -(1/2:ℝ)<toBasis v i ∧ toBasis v i≤1/2 at hi
    simpa using abs_le.mpr ⟨hi.1.le,hi.2⟩)

theorem latticeCell_norm {v : Source} (hv : v ∈ latticeCell) :
    ‖wrap v‖ = ‖toBasis v‖ := by
  refine le_antisymm (norm_basisWrap _) ?_
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs,←latticeCell_coord hv]
  exact norm_le_pi_norm _ i

theorem in_latticeCell {v : Source} (h : ‖toBasis v‖ < 1/2) : v ∈ latticeCell := by
  intro i _
  have k : |toBasis v i| < 1/2 := (norm_le_pi_norm (toBasis v) i).trans_lt h
  exact ⟨(abs_lt.mp k).1,(abs_lt.mp k).2.le⟩

theorem core_latticeCell {v : Source} (h : ‖v‖ ≤ coreRadius) : v ∈ latticeCell :=
  in_latticeCell ((basis_small h).trans_lt (by norm_num [gateRadius]))

end Ricci5.Kummer
