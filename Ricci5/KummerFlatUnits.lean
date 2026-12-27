import Ricci5.KummerFlatShape
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
An arbitrary period map in oriented orthonormal coordinates. The fourth
root of the covolume is only a choice of length unit. The resulting
presentation has exactly the same physical projection and deck group.
-/
noncomputable section
open Set Function
namespace Ricci5.Kummer
open Hopf

abbrev PeriodMap := Source ≃L[ℝ] Source

namespace PeriodMap
variable (A : PeriodMap)

def projection (x : Source) : Torus := basisWrap (A x)

theorem projection_surjective : Surjective (projection A) := basisWrap_surjective.comp A.surjective

theorem deck (x : Source) :
    projection A x = 0 ↔ ∃ n : Fin 4 → ℤ, A x = fun i => (n i : ℝ) := by
  constructor
  · intro hx
    have h (i : Fin 4) : ∃ n : ℤ, n • (1:ℝ) = A x i :=
      (AddCircle.coe_eq_zero_iff _).mp (congrFun hx i)
    choose n hn using h
    exact ⟨n,funext fun i => by simpa only [zsmul_eq_mul,mul_one] using (hn i).symm⟩
  · rintro ⟨n,hn⟩
    funext i
    change (↑(A x i) : UnitAddCircle) = 0
    rw [hn]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨n i, by rw [zsmul_eq_mul,mul_one]⟩

def covolume : ℝ := |A.toLinearEquiv.toLinearMap.det|⁻¹

theorem covolume_pos : 0 < covolume A :=
  inv_pos.mpr (abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero)

def lengthUnit : ℝ := covolume A ^ ((↑(4:ℕ) : ℝ)⁻¹)

theorem lengthUnit_pos : 0 < lengthUnit A := Real.rpow_pos_of_pos (covolume_pos A) _

theorem lengthUnit_four : lengthUnit A ^ 4 = covolume A :=
  Real.rpow_inv_natCast_pow (covolume_pos A).le (by decide)

def normalizedMap : PeriodMap where
  toFun x := lengthUnit A • A x
  invFun y := (lengthUnit A)⁻¹ • A.symm y
  left_inv x := by
    dsimp only
    rw [map_smul,A.symm_apply_apply,inv_smul_smul₀ (lengthUnit_pos A).ne']
  right_inv y := by
    dsimp only
    rw [map_smul,A.apply_symm_apply,smul_inv_smul₀ (lengthUnit_pos A).ne']
  map_add' x y := by rw [map_add,smul_add]
  map_smul' r x := by rw [map_smul,smul_comm]; rfl
  continuous_toFun := A.continuous.const_smul (lengthUnit A)
  continuous_invFun := A.symm.continuous.const_smul (lengthUnit A)⁻¹

@[instance_reducible] def shape : FlatShape where
  coord := normalizedMap A
  unimodular := by
    change |(lengthUnit A • A.toLinearEquiv.toLinearMap).det| = 1
    rw [LinearMap.det_smul,abs_mul,abs_pow,abs_of_pos (lengthUnit_pos A),
      show Module.finrank ℝ Source = 4 by simp [Source],lengthUnit_four,covolume,
      inv_mul_cancel₀ (abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero).ne']

theorem project_in_units (x : Source) :
    @wrap (shape A) ((lengthUnit A)⁻¹ • x) = projection A x := by
  change basisWrap (lengthUnit A • A ((lengthUnit A)⁻¹ • x)) = _
  rw [map_smul,smul_inv_smul₀ (lengthUnit_pos A).ne']
  rfl

theorem project_from_units (x : Source) :
    projection A (lengthUnit A • x) = @wrap (shape A) x := by
  rw [projection,map_smul]
  rfl

end PeriodMap
end Ricci5.Kummer
