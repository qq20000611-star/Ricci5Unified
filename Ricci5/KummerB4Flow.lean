import Ricci5.KummerB4SplitLeaf

/-! # The first and second normal derivatives are material derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
namespace Shift
variable (b : Shift X)
def n := axis - up b.β
omit [FiniteDimensional ℝ X] in
theorem J_axis : b.J axis = b.n := by rw [J,transport_apply,q_axis,one_smul,n]

def flow (g : Jet (Space X)) (x y : X) :=
  g.d b.n (up x) (up y) - g.val (up (b.d (up x))) (up y) -
    g.val (up x) (up (b.d (up y)))

def flowD (g : Jet (Space X)) (t : Space X) (x y : X) :=
  g.dd t b.n (up x) (up y) - g.d (up (b.d t)) (up x) (up y) -
  g.d t (up (b.d (up x))) (up y) - g.val (up (b.dd t (up x))) (up y) -
  g.d t (up x) (up (b.d (up y))) - g.val (up x) (up (b.dd t (up y)))

def acceleration (g : Jet (Space X)) (x y : X) :=
  b.flowD g b.n x y - b.flow g (b.d (up x)) y - b.flow g x (b.d (up y))

theorem split_S (g : Jet (Space X)) (x y : X) :
    (b.split g).S x y = b.flow g x y := by
  simp [←Jet.S_apply,split_d,J_axis,normal_B,first_apply,flow]
  ring

theorem split_DS (g : Jet (Space X)) (t x y : X) :
    (b.split g).DS t x y = b.flowD g (up t) x y := by
  simp [←Jet.DS_apply,split_dd,normal_B,normal_C,second_apply,K_apply,first_apply,J_axis,flowD]
  ring

theorem split_Q (g : Jet (Space X)) (x y : X) :
    (b.split g).Q x y = b.acceleration g x y := by
  simp [←Jet.Q_apply,split_dd,normal_B,normal_C,second_apply,K_apply,first_apply,J_axis,
    acceleration,flowD,flow,sub_eq_add_neg]
  ring

end Shift

end Ricci5.Kummer.Residual
