import Ricci5.KummerB4Block

/-! # Leaf metric, second fundamental form and its two derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

namespace Jet
variable (G : Jet (Space X))

def leaf : Jet X :=
  (slot2 x y => G.val (up x) (up y),
    slot3 t x y => G.d (up t) (up x) (up y),
    slot4 r t x y => G.dd (up r) (up t) (up x) (up y))
def S : Form X := slot2 x y => G.d axis (up x) (up y)
def DS : Tri X ℝ := slot3 t x y => G.dd (up t) axis (up x) (up y)
def Q : Form X := slot2 x y => G.dd axis axis (up x) (up y)

theorem leaf_val (x y : X) : G.val (up x) (up y) = G.leaf.val x y := rfl
theorem leaf_d (t x y : X) : G.d (up t) (up x) (up y) = G.leaf.d t x y := rfl
theorem leaf_dd (r t x y : X) : G.dd (up r) (up t) (up x) (up y) =
    G.leaf.dd r t x y := rfl
theorem S_apply (x y : X) : G.d axis (up x) (up y) = G.S x y := rfl
theorem DS_apply (t x y : X) : G.dd (up t) axis (up x) (up y) = G.DS t x y := rfl
theorem Q_apply (x y : X) : G.dd axis axis (up x) (up y) = G.Q x y := rfl

structure Orthogonal (k : ℝ) : Prop extends G.Sym where
  cross : ∀ x, G.val axis x = k * q x
  fixed : ∀ t x, G.d t axis x = 0
  fixed₂ : ∀ t u x, G.dd t u axis x = 0

variable {G} {k : ℝ}
theorem Sym.leaf (m : G.Sym) : G.leaf.Sym where
  base _ _ := m.base _ _
  first _ _ _ := m.first _ _ _
  second _ _ _ _ := m.second _ _ _ _
  commute i j := by
    ext x y
    rw [←leaf_dd,←leaf_dd,m.commute]

theorem Sym.s_symm (m : G.Sym) (x y : X) : G.S x y = G.S y x := m.first _ _ _

namespace Orthogonal
variable (h : G.Orthogonal k)
include h
omit [FiniteDimensional ℝ X] in
theorem fixed' (t x : Space X) : G.d t x axis = 0 := by rw [h.first,h.fixed]
omit [FiniteDimensional ℝ X] in
theorem fixed₂' (t u x : Space X) : G.dd t u x axis = 0 := by rw [h.second,h.fixed₂]
omit [FiniteDimensional ℝ X] in
theorem pairing (x : Space X) : G.val x axis = k * q x := by rw [h.base,h.cross]

theorem full (x y : Space X) : G.val x y = k * q x * q y + G.leaf.val (v x) (v y) := by
  have e (z : Space X) := show z = q z • axis + up (v z) from decompose z
  conv => lhs; rw [e x,e y]
  simp only [map_add,map_smul,add_apply,smul_apply,h.cross,h.pairing,
    q_axis,q_up,leaf_val,smul_eq_mul]
  ring

theorem vert (x : Space X) (y : X) : G.val x (up y) = G.leaf.val (v x) y := by
  simp [h.full]

end Orthogonal
end Jet

end Ricci5.Kummer.Residual
