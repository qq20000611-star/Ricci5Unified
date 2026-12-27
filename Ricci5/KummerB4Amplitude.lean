import Ricci5.KummerB4SplitLeaf
import Ricci5.KummerB4Scalar
import Ricci5.KummerB4Evolution

/-! # Linearity of the frame and the material time action on corrections -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
namespace Shift
variable (b : Shift X)
variable (g : Jet (Space X)) (dt : Form (Space X))
    (F c : X) (dc : Lin (Space X) X) (s : ℝ)

theorem amplitude :
    b.split (s • g) = s • b.split g := by
  apply jet_ext <;> intros <;>
    simp only [split_val,split_d,split_dd,Jet.smul_val,Jet.smul_d,Jet.smul_dd,
      smul_apply,smul_add]

theorem evolution_scale (x y : Space X) :
    evolution (s • g) (s • dt) F c dc x y = s * evolution g dt F c dc x y := by
  simp only [evolution,Jet.smul_val,Jet.smul_d,smul_apply,smul_eq_mul]; ring

theorem evolution_add (h : Jet (Space X)) (dh : Form (Space X)) (x y : Space X) :
    evolution (g+h) (dt+dh) F c dc x y =
    evolution g dt F c dc x y + evolution h dh F c dc x y := by
  simp only [evolution,Jet.add_val,Jet.add_d,add_apply]; ring

end Shift

end Ricci5.Kummer.Residual
