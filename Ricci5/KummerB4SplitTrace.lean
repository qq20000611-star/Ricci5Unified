import Ricci5.KummerB4Flow
import Ricci5.KummerB4MovingTrace
import Ricci5.KummerB4Transverse

/-! # The two differentiated fields use the same infinitesimal frame -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
namespace Shift
variable (b : Shift X)
variable (g : Jet (Space X))
def rotation (t : Space X) : Lin X X := q t • (b.d.comp up)
def firstForm : Form X := (b.split g).S
def materialD (t : Space X) : Form X :=
  bundle2 (b.flowD g t)
    (by unfold flowD; slots) (by unfold flowD; slots)
    (by unfold flowD; slots) (by unfold flowD; slots)

omit [FiniteDimensional ℝ X] in
theorem rotation_apply (t : Space X) (x : X) :
    b.rotation t x = q t • b.d (up x) := rfl

theorem gd_split (t : Space X) :
    (b.split g).gd t = g.gd (b.J t) - slotsD g.leaf.val (b.rotation t) := by
  apply ContinuousLinearMap.ext; intro x
  apply ContinuousLinearMap.ext; intro y
  simp only [Jet.gd,bundle2_apply,split_d,normal_B,vertical_up,first_apply,J_up,sub_apply,
    slotsD_apply,←Jet.leaf_val,rotation_apply,map_neg,neg_apply,map_smul,smul_apply]
  abel

theorem SD_split (t : Space X) :
    (b.split g).SD t = b.materialD g (b.J t) - slotsD (b.firstForm g) (b.rotation t) := by
  apply ContinuousLinearMap.ext; intro x
  apply ContinuousLinearMap.ext; intro y
  simp only [Jet.SD,bundle2_apply,split_dd,firstForm,sub_apply,slotsD_apply,split_S,materialD,
    flowD,flow,rotation_apply,normal_B,normal_C,second_apply,K_apply,first_apply,J_axis,
    J_up,vertical_up,vertical_axis,q_axis,q_up,map_zero,zero_apply,one_smul,zero_smul,smul_zero,
    neg_zero,sub_zero,zero_sub,map_neg,neg_apply,map_smul,smul_apply,map_add,add_apply,
    smul_eq_mul]
  ring

theorem trace_split (a : Frame X ι) {r : Sharp X} (m : g.leaf.Metric r)
    (t : Space X) :
    a.trace r ((b.split g).SD t) +
      a.trace (derivInv r ((b.split g).gd t)) (b.split g).S =
    a.trace r (b.materialD g (b.J t)) +
      a.trace (derivInv r (g.gd (b.J t))) (b.firstForm g) := by
  rw [b.SD_split,b.gd_split]
  exact trace_change m _ _ _ _ _

end Shift

end Ricci5.Kummer.Residual
