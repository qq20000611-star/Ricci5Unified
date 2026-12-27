import Ricci5.KummerProductAtlasGroup

/-! # The odd components are exactly the mixed tensor entries -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

def weight (g : G) (i : Ix) : ℝ := if i = 0 then angle g 1 else 1

theorem turn_zero (g : G) (x : E) : turn g x 0 = angle g (x 0) := by
  obtain ⟨⟨p,t⟩,rfl⟩ := flat.surjective x
  rw [turn_flat]
  rfl

theorem turn_succ (g : G) (x : E) (i : Fin 4) : turn g x i.succ = x i.succ := by
  obtain ⟨⟨p,t⟩,rfl⟩ := flat.surjective x
  rw [turn_flat]
  fin_cases i <;> rfl

theorem turn_e (g : G) (i : Ix) : turn g (e i) = weight g i • e i := by
  ext j
  cases j using Fin.cases with
  | zero =>
    rw [turn_zero]
    by_cases h : i = 0 <;> simp [weight,e,h,Ne.symm]
  | succ j =>
    rw [turn_succ]
    by_cases h : i = 0 <;> simp [weight,e,h]

def factor (g : G) (c : J) := weight g c.val.1 * weight g c.val.2

theorem sign_apply (g : G) (h : Fibre) (c : J) :
    sign g h c = factor g c * h c := by
  change value h (turn g (e c.val.1)) (turn g (e c.val.2)) = _
  rw [turn_e,turn_e]
  have k := (value_e h c.val.1 c.val.2).trans (congrArg h (key_of c))
  simp only [value,map_smul,_root_.smul_apply,smul_eq_mul,factor] at k ⊢
  rw [k]; ring

def odd (c : J) : Bool := (c.val.1 == 0) != (c.val.2 == 0)

theorem factor_eq (g : G) (c : J) :
    factor g c = if g.toAdd.2 = 0 then 1 else if odd c then -1 else 1 := by
  by_cases h : g.toAdd.2 = 0 <;> by_cases i : c.val.1 = 0 <;>
    by_cases j : c.val.2 = 0 <;> simp [h,factor,weight,angle,i,j,odd]

end Ricci5.ProductAtlas
