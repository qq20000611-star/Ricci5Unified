import Ricci5.KummerB4Background
import Ricci5.KummerB4Interior

/-! # Freezing the slice removes all shift and prescribed-gauge terms -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]

theorem Shift.zero_split (g : Jet (Space X)) : (0 : Shift X).split g = g := by
  have e (x : Space X) : (0 : Shift X).J x = x := by simp [J,transport_apply,β]
  have b (x y : Space X) : (0 : Shift X).normal.B x y = 0 := by simp [normal_B,first_apply,d]
  have c (x y z : Space X) : (0 : Shift X).normal.C x y z = 0 := by
    simp [normal_C,second_apply,dd,d]
  have k (x y : Space X) : (0 : Shift X).K x y = 0 := by simp [K_apply,first_apply,d]
  apply jet_ext
  · intro x y; rfl
  · simp [split_d,e,b]
  simp [split_dd,e,b,c,k]

namespace Base
def frozen (g : Jet X) (r : Sharp X) (k : ℝ) : Base X :=
  (0,g.product k,sharpBlock k r,k,0)

theorem material_zero (h : Jet (Space X)) (dt : Form (Space X)) (x y : Space X) :
    material h dt x y 0 0 = dt x y := by
  simp [material,Shift.evolution,Shift.transportRate,lie,Shift.insert_apply]

theorem frozen_action (a : Frame X ι) (x y : Space X) (g : Jet X) (r : Sharp X) (k : ℝ)
    (z : ChangeField X) :
    action a.axial x y (frozen g r k) z = interior a g r k z.1 z.2 x y := by
  simp only [action,frozen,drift,shift,metric,sharp,speed,material_zero,
    Shift.zero_split,interior]

end Base

end Ricci5.Kummer.Residual
