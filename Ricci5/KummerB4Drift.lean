import Ricci5.KummerB4Flow
import Ricci5.KummerB4Evolution

/-! # The axis gauge and the time action on the unperturbed blocks -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
namespace Shift
variable (b : Shift X)
def axisD (d : ℝ) : Lin (Space X) (Space X) := q.smulRight (d • axis)

theorem axis_action (d d' : ℝ) (x : Space X) :
    b.insert (d • axis) (axisD d') x =
    q x • (d' • axis + up (d • b.d axis + d' • b.β)) := by
  simp only [insert_apply,axisD,ContinuousLinearMap.smulRight_apply,q_J,map_smul,map_add,
    shear_apply,q_axis,one_smul,smul_add]
  module

variable {g : Jet (Space X)} {k : ℝ}
    (kt : ℝ) (dt : Form X) (F c : X) (dc : Lin (Space X) X)
    (d d' : ℝ)

def timeHH (g : Jet (Space X)) (x y : X) :=
  dt x y - g.d (up c) (up x) (up y) -
    g.val (up (dc (up x))) (up y) - g.val (up x) (up (dc (up y)))

def corrected (g : Jet (Space X)) (x y : Space X) :=
  evolution g (block kt dt) F c dc x y - lie g (d • axis) (b.insert (d • axis) (axisD d')) x y

theorem corrected_HH (g : Jet (Space X)) (x y : X) :
    b.corrected kt dt F c dc d d' g (up x) (up y) =
      timeHH dt c dc g x y - d * g.d axis (up x) (up y) := by
  simp [corrected,evolution,block_apply,transportRate,lie,axis_action,timeHH]
  abel

variable (h : g.Orthogonal k)
include h

theorem corrected_0H (x : X) :
    b.corrected kt dt F c dc d d' g axis (up x) =
      g.leaf.val F x - g.leaf.val (d • b.d axis + d' • b.β) x := by
  simp [corrected,evolution,block_apply,transportRate,lie,axis_action,h.fixed,h.cross,
    Jet.leaf_val]

theorem corrected_00 :
    b.corrected kt dt F c dc d d' g axis axis = kt - 2 * k * d' := by
  simp [corrected,evolution,block_apply,transportRate,lie,axis_action,h.fixed,h.cross,
    h.pairing]
  ring

end Shift

end Ricci5.Kummer.Residual
