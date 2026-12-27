import Ricci5.KummerB4Compatibility

/-! # The two representations have exactly the same modified curvature -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

namespace Shift
variable (b : Shift X) (s : b.Sym)
variable {g h : Jet (Space X)} {r d : Sharp (Space X)}

def sharp (r : Sharp (Space X)) := dualMove b.J.symm r

include s
theorem coord_sym (m : g.Sym) : (b.coord g).Sym := by
  apply m.act
  intro x y
  apply ContinuousLinearMap.ext; intro z
  rw [raw_C,raw_C,s]

theorem coord_metric (m : g.Metric r) : (b.coord g).Metric (b.sharp r) :=
  m.move (b.coord_sym s m.toSym) b.J.symm (fun _ _ => rfl)

theorem split_sym (m : g.Sym) : (b.split g).Sym :=
  (b.pulls s g).sym (b.coord_sym s m)

theorem split_metric (m : g.Metric r) : (b.split g).Metric r :=
  ⟨b.split_sym s m.toSym,m.positive,m.right,m.left⟩

theorem modified_eq {ι : Type*} [Fintype ι] (a : Frame (Space X) ι)
    (m : g.Metric r) (n : h.Metric d) (x y : Space X) :
    modified a (b.coord g) (b.sharp r) (b.coord h) (b.sharp d) (b.J x) (b.J y) =
      modified a (b.split g) r (b.split h) d x y :=
  ((b.pulls s h).natural (b.coord_metric s n) (b.split_metric s n)
    (b.pulls s g) (b.coord_metric s m) (b.split_metric s m) a x y).symm

end Shift

end Ricci5.Kummer.Residual
