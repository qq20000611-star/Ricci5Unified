import Ricci5.HopfCap
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
The four circle coordinates refer to a lattice basis. The Euclidean coordinates
on the universal cover are orthonormal for the flat hyper-Kähler model.
The map from Euclidean coordinates to the period basis has unit absolute
determinant after choosing the length unit. It need not be orthogonal.
-/
noncomputable section
open Set Function Metric MeasureTheory
namespace Ricci5.Kummer
open Hopf

class FlatShape where
  coord : Source ≃L[ℝ] Source
  unimodular : |coord.toLinearEquiv.toLinearMap.det| = 1

@[instance_reducible] def squareShape : FlatShape where
  coord := ContinuousLinearEquiv.refl ℝ Source
  unimodular := by
    change |(LinearMap.id : Source →ₗ[ℝ] Source).det| = 1
    rw [LinearMap.det_id,abs_one]

def basisWrap (x : Source) : Torus := fun i => (x i : UnitAddCircle)

@[fun_prop] theorem continuous_basisWrap : Continuous basisWrap :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)

theorem basisWrap_add (x y : Source) : basisWrap (x+y) = basisWrap x + basisWrap y :=
  funext fun _ => AddCircle.coe_add _ _ _

theorem norm_basisWrap (v : Source) : ‖basisWrap v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact (QuotientAddGroup.norm_mk_le_norm (S:=AddSubgroup.zmultiples (1:ℝ))).trans (norm_le_pi_norm v i)

theorem basisWrap_surjective : Surjective basisWrap := by
  intro t
  choose w hw using fun i => (show ∃ r : ℝ, (r : UnitAddCircle) = t i from
    QuotientAddGroup.mk_surjective _)
  exact ⟨w,funext hw⟩

abbrev gateRadius : ℝ := 1/16
theorem gate_le_eighth : gateRadius ≤ 1/8 := by norm_num [gateRadius]
theorem gate_le_quarter : gateRadius ≤ 1/4 := by norm_num [gateRadius]

variable [flatShapeData : FlatShape]

def toBasis := flatShapeData.coord

def shapeBound : ℝ := max 1 (max ‖toBasis.toContinuousLinearMap‖
  ‖toBasis.symm.toContinuousLinearMap‖)

theorem shape_one : 1 ≤ shapeBound := le_max_left _ _
theorem shape_pos : 0 < shapeBound := zero_lt_one.trans_le shape_one

theorem basis_bound (x : Source) : ‖toBasis x‖ ≤ shapeBound * ‖x‖ :=
  (toBasis.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_left _ _)) (norm_nonneg _))

theorem basis_inv_bound (x : Source) : ‖toBasis.symm x‖ ≤ shapeBound * ‖x‖ :=
  (toBasis.symm.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_right _ _)) (norm_nonneg _))

def coreRadius : ℝ := gateRadius / shapeBound

theorem coreRadius_pos : 0 < coreRadius := div_pos (by norm_num [gateRadius]) shape_pos
theorem coreRadius_le : coreRadius ≤ gateRadius :=
  div_le_self (by norm_num [gateRadius]) shape_one
theorem core_le_eighth : coreRadius ≤ 1/8 := coreRadius_le.trans (by norm_num [gateRadius])
theorem core_le_quarter : coreRadius ≤ 1/4 := coreRadius_le.trans (by norm_num [gateRadius])
theorem core_le_one : coreRadius ≤ 1 := coreRadius_le.trans (by norm_num [gateRadius])

theorem shape_core : shapeBound * coreRadius = gateRadius :=
  mul_div_cancel₀ _ shape_pos.ne'

theorem basis_small {x : Source} (h : ‖x‖ ≤ coreRadius) :
    ‖toBasis x‖ ≤ gateRadius :=
  (basis_bound x).trans ((mul_le_mul_of_nonneg_left h shape_pos.le).trans_eq shape_core)

def wrap (x : Source) : Torus := basisWrap (toBasis x)
@[fun_prop] theorem continuous_wrap : Continuous wrap :=
  continuous_basisWrap.comp toBasis.continuous

theorem wrap_neg (x : Source) : wrap (-x) = -wrap x := by
  rw [wrap,map_neg]
  exact funext fun i => AddCircle.coe_neg 1 (x:=toBasis x i)

theorem wrap_onto_basis (x : Source) : wrap (toBasis.symm x) = basisWrap x := by
  rw [wrap,ContinuousLinearEquiv.apply_symm_apply]

theorem wrap_surjective : Surjective wrap := basisWrap_surjective.comp toBasis.surjective

theorem wrap_bound (x : Source) : ‖wrap x‖ ≤ shapeBound * ‖x‖ :=
  (norm_basisWrap _).trans (basis_bound x)

theorem wrap_bound_core {x : Source} (h : ‖x‖ < coreRadius) : ‖wrap x‖ < gateRadius :=
  (wrap_bound _).trans_lt ((mul_lt_mul_of_pos_left h shape_pos).trans_eq shape_core)

theorem wrap_bound_part {x : Source} {r : ℝ} (h : ‖x‖ < coreRadius*r) :
    ‖wrap x‖ < gateRadius*r :=
  (wrap_bound _).trans_lt ((mul_lt_mul_of_pos_left h shape_pos).trans_eq
    (by rw [←mul_assoc,shape_core]))

end Ricci5.Kummer
