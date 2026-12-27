import Ricci5.KummerB4Velocity

/-! # The classical residual uses only the alternating material derivative -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

namespace Shift
variable (b : Shift X)

def evolution (g : Jet (Space X)) (dt : Form (Space X)) (F c : X)
    (dc : Lin (Space X) X) (x y : Space X) :=
  dt x y - g.d (up c) x y + g.val (transportRate F dc x) y + g.val x (transportRate F dc y)

theorem rate_lie (g : Jet (Space X)) (dt : Form (Space X)) (p c : X)
    (dc : Lin (Space X) X) (x y : Space X) :
    b.rate g dt p (b.J x) (b.J y) -
        lie (b.coord g) (up c) (up.comp dc) (b.J x) (b.J y) =
      evolution g dt (b.twist p c dc) c dc x y := by
  rw [b.lie_basis,rate_apply,q_J,q_J,shear_J,shear_J,evolution,
    ← b.cancelled,← b.cancelled]
  simp only [lie,map_sub,sub_apply]
  ring

variable {ι : Type*} [Fintype ι] (a : Frame (Space X) ι) (k : ℝ)
    (f : Jet (Space X)) (r : Sharp (Space X))
    (g : Jet (Space X)) (d : Sharp (Space X))
    (dt : Form (Space X)) (F c : X) (dc : Lin (Space X) X)
    (u : Space X) (du : Lin (Space X) (Space X))

def operator (x y : Space X) :=
  evolution g dt F c dc x y + k * modified a (b.split f) r (b.split g) d x y -
    lie g u (b.insert u du) x y

theorem operator_classical (s : b.Sym) (m : f.Metric r) (n : g.Metric d) (p : X)
    (x y : Space X) :
    b.operator a k f r g d dt (b.twist p c dc) c dc u du x y =
    residual a k (b.coord f) (b.sharp r) (b.coord g) (b.sharp d) (b.rate g dt p)
      (up c+u) ((⇑(up.comp dc)) + ⇑du) (b.J x) (b.J y) := by
  rw [residual,lie_add,b.lie_basis g u du,b.modified_eq s _ m n,operator,←b.rate_lie]
  ring

end Shift

end Ricci5.Kummer.Residual
