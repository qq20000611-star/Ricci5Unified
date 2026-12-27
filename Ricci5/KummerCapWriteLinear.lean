import Ricci5.KummerCapWriteSupport

/-! # The multiplier is a real linear map on the three phase components -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

variable [FlatShape]

open Kummer.PeriodFrame

def frame (v : Spin) : Spin →ₗ[ℝ] Spin where
  toFun := axes v
  map_add' x y := by
    have e : ALE.pure (x+y) = ALE.pure x + ALE.pure y := by
      ext <;> simp [ALE.pure,imaginary]
    simp only [axes,ALE.localAxes,e,mul_add,add_mul,map_add,smul_add]
  map_smul' t x := by
    have e : ALE.pure (t • x) = t • ALE.pure x := by
      ext <;> simp [ALE.pure,imaginary]
    simp only [axes,ALE.localAxes,e,mul_smul_comm,smul_mul_assoc,map_smul,RingHom.id_apply]
    rw [smul_comm]

def insert (v : Spin) (d : Bool) (p : C2) : Spin →ₗ[ℝ] Form C2 where
  toFun u := put v u d p
  map_add' x y := by
    change emission (radius v) (frame v (x+y)) d p = _
    rw [map_add]
    apply ContinuousLinearMap.ext
    intro i
    apply ContinuousLinearMap.ext
    intro j
    simp only [put,add_apply,Mark.Symm.polar (symmetric _ _ _ _) i j,diag,ALE.compactMode,ALE.fibreMode,
      Pi.add_apply]
    simp only [show ∀ x, frame v x = axes v x from fun _ => rfl]
    ring
  map_smul' t x := by
    change emission (radius v) (frame v (t • x)) d p = _
    rw [map_smul]
    apply ContinuousLinearMap.ext
    intro i
    apply ContinuousLinearMap.ext
    intro j
    simp only [put,smul_apply,Mark.Symm.polar (symmetric _ _ _ _) i j,diag,ALE.compactMode,ALE.fibreMode,
      Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp only [show ∀ x, frame v x = axes v x from fun _ => rfl]
    ring

end Ricci5.CapWrite
