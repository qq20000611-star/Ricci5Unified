import Ricci5.KummerB4Coefficient

/-! # All high path slots disappear from the split expression -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]


namespace Coefficient
variable (B : Coefficient X P) (u : Low P) (v : High P)
theorem reduced : (B.shift u v).reduced = (B.shift u 0).reduced := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply ContinuousLinearMap.ext; intro x
  apply ContinuousLinearMap.ext; intro y
  change (B.shift u v).reduced.dd x y = (B.shift u 0).reduced.dd x y
  rw [Shift.reduced_dd,Shift.reduced_dd]
  simp only [shift,Shift.dd,bundle2_apply,q_axis,one_smul,smul_add]
  abel

theorem split (g : Jet (Space X)) :
    (B.shift u v).split g = (B.shift u 0).split g := by
  rw [←Shift.reduced_split, reduced, Shift.reduced_split]

theorem transport :
    Shift.transportRate (B.mixed u) (B.dc u v) = Shift.transportRate (B.mixed u) (B.dc u 0) := by
  apply ContinuousLinearMap.ext; intro x
  simp [Shift.transportRate,dc]

theorem operator (a : Frame (Space X) ι) (k : ℝ) (f : Jet (Space X)) (r : Sharp (Space X))
    (g : Jet (Space X)) (b : Sharp (Space X)) (t : Form (Space X))
    (U : Space X) (D : Lin (Space X) (Space X)) (x y : Space X) :
    (B.shift u v).operator a k f r g b t ((B.shift u v).twist (B.st u v) (B.c u) (B.dc u v))
      (B.c u) (B.dc u v) U D x y =
    (B.shift u 0).operator a k f r g b t (B.mixed u) (B.c u) (B.dc u 0) U D x y := by
  rw [force,Shift.operator,Shift.operator,split,split B u v g,
    Shift.evolution,Shift.evolution,transport]
  rfl
end Coefficient
end Weak

end Ricci5.Kummer.Residual
