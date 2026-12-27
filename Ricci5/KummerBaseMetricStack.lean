import Ricci5.KummerProductAtlasEquivariance
import Ricci5.KummerCollarDescent
import Ricci5.KummerB4Shear
import Ricci5.KummerCalculusSpacetime

/-! # Adding the unit axial direction to transverse data -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BaseMetric

open ProductAtlas Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open Kummer.Residual (Form Space)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
variable {M : Mark.Tensor} {v w : Spin} {x y : E} 
  {S T α t : ℝ} {z : Y}

def tangent : Space C2 ≃L[ℝ] Space5 := (ContinuousLinearEquiv.prodComm ℝ ℝ C2).trans group
def placed : Space C2 ≃L[ℝ] E := tangent.trans eu

def lateral (x : E) := (flat.symm x).1
def height (x : E) := (flat.symm x).2

theorem height_eq (x : E) : height x = x 0 := rfl
theorem placed_apply (p : Space C2) : placed p = flat (p.2,p.1) := rfl
theorem split (x : E) : flat (lateral x,height x) = x := flat.apply_symm_apply x

def block (M : Mark.Tensor) : Form Space5 :=
  let m := (ContinuousLinearMap.snd ℝ ℝ C2).comp tangent.symm.toContinuousLinearMap
  let a := (ContinuousLinearMap.fst ℝ ℝ C2).comp tangent.symm.toContinuousLinearMap
  Kummer.Residual.bundle (fun x => (a x) • a + (M (m x)).comp m)
    (by intro x y; apply ContinuousLinearMap.ext; intro z; simp [add_mul]; ring)
    (by intro r x; apply ContinuousLinearMap.ext; intro z; simp [mul_assoc])

def stack (M : Mark.Tensor) := read (block M)

theorem block_eval (M : Mark.Tensor) (x y : Space5) :
    block M x y = height (eu x) * height (eu y) + M (lateral (eu x)) (lateral (eu y)) := rfl

theorem value_stack (m : Mark.Symm M) (x y : E) :
    value (stack M) x y = height x * height y + M (lateral x) (lateral y) := by
  have h (x y : Space5) : block M x y = block M y x := by
    rw [block_eval,block_eval,m,mul_comm]
  change build (read (block M)) _ _ = _
  rw [build_read h,block_eval,eu.apply_symm_apply,eu.apply_symm_apply]

end Ricci5.BaseMetric
