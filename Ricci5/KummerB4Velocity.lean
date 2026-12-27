import Ricci5.KummerB4Isometry

/-! # Gauge derivatives at fixed product coordinates and in the split basis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

namespace Shift

variable (b : Shift X)
def rate (g : Jet (Space X)) (dt : Form (Space X)) (p : X) : Form (Space X) :=
  slot2 x y => dt (shear b.β x) (shear b.β y) +
    g.val (q x • up p) (shear b.β y) + g.val (shear b.β x) (q y • up p)

theorem rate_apply (g : Jet (Space X)) (dt : Form (Space X)) (p : X) (x y : Space X) :
    b.rate g dt p x y = dt (shear b.β x) (shear b.β y) +
      g.val (q x • up p) (shear b.β y) + g.val (shear b.β x) (q y • up p) := rfl

def insert (u : Space X) (du : Lin (Space X) (Space X)) : Lin (Space X) (Space X) :=
  slot x => q x • up (b.d u) + shear b.β (du (b.J x))

theorem insert_apply (u : Space X) (du : Lin (Space X) (Space X)) (x : Space X) :
    b.insert u du x = q x • up (b.d u) + shear b.β (du (b.J x)) := rfl

omit [FiniteDimensional ℝ X] in
@[simp] theorem shear_J (x : Space X) : shear b.β (b.J x) = x := shear_transport _ _

theorem lie_basis (g : Jet (Space X)) (u : Space X) (du : Lin (Space X) (Space X))
    (x y : Space X) :
    lie (b.coord g) u du (b.J x) (b.J y) = lie g u (b.insert u du) x y := by
  simp only [lie,coord,LinearJet.act_val,LinearJet.act_d,raw_A,raw_B,q_J,shear_J,
    insert_apply,map_add,add_apply]
  ring

/-- The vertical component of the commutator and the alternating path derivative. -/
def twist (p c : X) (dc : Lin (Space X) X) :=
  p - dc axis + dc (up b.β) - b.d (up c)

def transportRate (F : X) (dc : Lin (Space X) X) : Lin (Space X) (Space X) :=
  slot x => up (q x • F - dc (vertical x))

theorem cancelled (p c : X) (dc : Lin (Space X) X) (x : Space X) :
    q x • up p - b.insert (up c) (up.comp dc) x =
    transportRate (b.twist p c dc) dc x := by
  have e : dc (b.J x) = q x • dc axis + dc (vertical x) - q x • dc (up b.β) := by
    rw [J,transport_apply]
    conv => lhs; arg 2; lhs; rw [decompose x]
    simp only [map_sub,map_add,map_smul]
  rw [insert_apply,ContinuousLinearMap.comp_apply,shear_up,e]
  simp only [transportRate,bundle_apply,twist,map_sub,map_add,map_smul,smul_sub,smul_add]
  abel

end Shift

end Ricci5.Kummer.Residual
