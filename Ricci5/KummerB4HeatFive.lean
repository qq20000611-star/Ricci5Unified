import Ricci5.KummerB4HeatEquivariance
import Ricci5.KummerB4Block

/-! # The standard four transverse coordinates and the single axial coordinate -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Ricci5.Kummer.AxisHeat
namespace FlatCylinder
variable {Ξ : Type*}

abbrev Four := Fin 4 → ℝ

def five : Space Four ≃ₗ[ℝ] E where
  toFun x := WithLp.toLp 2 (Fin.cons x.1 x.2)
  invFun y := (y 0,fun i => y i.succ)
  left_inv x := by simp
  right_inv y := by
    ext i
    cases i using Fin.cases <;> simp
  map_add' x y := by
    ext i
    cases i using Fin.cases <;> simp
  map_smul' c x := by
    ext i
    cases i using Fin.cases <;> simp

theorem five_unit (i : Ix) : ‖five.symm (e i)‖ ≤ 1 := by
  change ‖((e i) 0,fun j : Fin 4 => (e i) j.succ)‖ ≤ 1
  rw [Prod.norm_def]
  exact max_le ((PiLp.norm_apply_le (e i) 0).trans_eq (norm_e i))
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j =>
      (PiLp.norm_apply_le (e i) j.succ).trans_eq (norm_e i))

theorem five_axis : five.symm (e 0) = (axis : Space Four) := by
  change ((e 0) 0,fun j : Fin 4 => (e 0) j.succ) = _
  simp [e,axis]
  rfl

theorem five_succ (i : Fin 4) : five.symm (e i.succ) = up (Pi.single i (1:ℝ)) := by
  change ((e i.succ) 0,fun j : Fin 4 => (e i.succ) j.succ) = (0,Pi.single i (1:ℝ))
  apply Prod.ext
  · simp [e]
  funext j
  simp [e,Pi.single_apply]

theorem five_flip (z : Space Four) : flip five z = (z.1,-z.2) := by
  apply five.injective
  rw [flip_eq]
  ext i
  cases i using Fin.cases <;> simp [five,reflectSign]

end FlatCylinder

end Ricci5.Kummer.Residual
