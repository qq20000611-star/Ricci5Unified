import Ricci5.KummerB4Shift
import Ricci5.KummerB4Natural

/-! # The transported two-jet in the split basis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

namespace Shift
variable (b : Shift X)

def raw : LinearJet (Space X) :=
  (shear b.β, slot2 x y => q y • up (b.d x), slot3 t x y => q y • up (b.dd t x))

def normal : LinearJet (Space X) :=
  (ContinuousLinearMap.id ℝ _, slot2 x y => -(q x • up (b.first (vertical y))),
    slot3 t x y => -(q t • up (b.second (vertical x) (vertical y))) -
      q x • up (b.second t (vertical y)))

theorem raw_A : b.raw.A = shear b.β := rfl
theorem raw_B (x y : Space X) : b.raw.B x y = q y • up (b.d x) := rfl
theorem raw_C (t x y : Space X) : b.raw.C t x y = q y • up (b.dd t x) := rfl
theorem normal_A (x : Space X) : b.normal.A x = x := rfl
theorem normal_B (x y : Space X) :
    b.normal.B x y = -(q x • up (b.first (vertical y))) := rfl
theorem normal_C (t x y : Space X) :
    b.normal.C t x y = -(q t • up (b.second (vertical x) (vertical y))) -
      q x • up (b.second t (vertical y)) := rfl

theorem relates (s : b.Sym) : (b.chart s).Relates b.raw b.normal := by
  constructor
  · intro y
    exact (shear_transport b.β y).symm
  · intro x y
    change b.normal.B x y = b.raw.B (b.J x) (b.J y) + shear b.β (b.K x y)
    rw [raw_B,q_J,shear_apply,q_K,zero_smul,add_zero,K_apply,normal_B,first_apply,first_apply]
    abel
  · intro t x y
    simp only [chart,raw_A,raw_B,raw_C,q_J,q_K,normal_C,shear_apply,q_T,
      zero_smul,add_zero]
    simp only [T_apply,second_apply,map_add,smul_add]
    abel

def coord (h : Jet (Space X)) := b.raw.act h
def split (h : Jet (Space X)) :=
  b.normal.act (h.along b.J.toContinuousLinearMap b.K)

theorem pulls (s : b.Sym) (h : Jet (Space X)) :
    (b.chart s).Pulls (b.coord h) (b.split h) := (b.relates s).pulls _

theorem coord_add (g h : Jet (Space X)) :
    b.coord (g+h) = b.coord g + b.coord h := b.raw.add g h

theorem split_add (g h : Jet (Space X)) :
    b.split (g+h) = b.split g + b.split h := by
  rw [split,Jet.along_add,LinearJet.add]; rfl

theorem split_val (g : Jet (Space X)) : (b.split g).val = g.val := rfl
theorem split_d (g : Jet (Space X)) (x y z : Space X) :
    (b.split g).d x y z = g.d (b.J x) y z + g.val (b.normal.B x y) z +
      g.val y (b.normal.B x z) := rfl

end Shift

end Ricci5.Kummer.Residual
