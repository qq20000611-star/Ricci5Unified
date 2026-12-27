import Ricci5.KummerB4SmoothBase
import Ricci5.KummerB4Insert
import Ricci5.KummerB4QuadraticDiff

/-! # First and second homogeneous expressions in the moving frame -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {I : Type*} {d : Grid I} {w u : I → ℝ}

namespace Base
variable (a : Frame (Space X) ι) (x y : Space X) (p : Base X)
def quadTerm (a : Frame (Space X) ι) (x y : Space X)
    (q : Base X × Form (Space X) × Sharp (Space X)) (h : Jet (Space X)) :=
  spatialError a (q.1.shift.split q.1.metric) q.1.sharp q.2.1 q.2.2 q.1.speed
    (q.1.shift.split h) x y

def parameters (h : Jet (Space X)) (r : Sharp (Space X)) :=
  (p,(p.metric+h).val,r)

theorem quadTerm_eval (h : Jet (Space X)) (r : Sharp (Space X)) :
    quadTerm a x y (p.parameters h r) h = second a x y p h r := rfl

theorem linear_degree : Homogeneous 1 (action a x y) where
  smooth := by fun_prop
  scale b h s := by rw [action_smul,pow_one,smul_eq_mul]

theorem quad_degree : Homogeneous 2 (quadTerm a x y) where
  smooth := by unfold quadTerm; fun_prop
  scale b h s := by rw [quadTerm,quadTerm,Shift.amplitude,spatialError_smul,smul_eq_mul]

theorem zero_action (p : Base X) : action a x y p 0 = 0 := by
  simpa only [zero_smul,zero_mul] using p.action_smul a x y 0 0

theorem second_zero (p : Base X) (r : Sharp (Space X)) : second a x y p 0 r = 0 := by
  have e := (quad_degree a x y).scale (p.parameters 0 r) 0 0
  simpa only [zero_smul,zero_pow (by decide : 2 ≠ 0),quadTerm_eval] using e

end Base

end Ricci5.Kummer.Residual
