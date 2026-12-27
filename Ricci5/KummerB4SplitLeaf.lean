import Ricci5.KummerB4Isometry
import Ricci5.KummerB4Leaf
import Ricci5.KummerB4Reduced

/-! # Normal transport leaves the fibre two-jet unchanged -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
namespace Shift
variable (b : Shift X)
@[simp] theorem normal_B₀ (x : Space X) : b.normal.B x axis = 0 := by simp [normal_B]
@[simp] theorem normal_C₀ (t x : Space X) : b.normal.C t x axis = 0 := by simp [normal_C]
@[simp] theorem q_B (x y : Space X) : q (b.normal.B x y) = 0 := by simp [normal_B]
@[simp] theorem q_C (t x y : Space X) : q (b.normal.C t x y) = 0 := by simp [normal_C]

theorem split_dd (g : Jet (Space X)) (t x y z : Space X) :
    (b.split g).dd t x y z = g.dd (b.J t) (b.J x) y z + g.d (b.K t x) y z +
    g.d (b.J x) (b.normal.B t y) z + g.d (b.J x) y (b.normal.B t z) +
    g.d (b.J t) (b.normal.B x y) z + g.val (b.normal.C t x y) z +
    g.val (b.normal.B x y) (b.normal.B t z) + g.d (b.J t) y (b.normal.B x z) +
    g.val (b.normal.B t y) (b.normal.B x z) + g.val y (b.normal.C t x z) := rfl

theorem split_orthogonal (s : b.Sym) {g : Jet (Space X)} {k : ℝ}
    (e : g.Orthogonal k) : (b.split g).Orthogonal k := by
  refine ⟨b.split_sym s e.toSym,e.cross,?_,?_⟩
  · intro t x
    simp [split_d,e.fixed,e.cross]
  · intro t u x
    simp [split_dd,e.fixed₂,e.fixed,e.cross]

theorem split_leaf (g : Jet (Space X)) :
    (b.split g).leaf = g.leaf := by
  apply jet_ext
  · intro x y; rfl
  · intro x y z
    simp [←Jet.leaf_d,split_d,normal_B]
  · intro t x y z
    simp [←Jet.leaf_dd,split_dd,normal_B,normal_C,K_apply]

end Shift

end Ricci5.Kummer.Residual
