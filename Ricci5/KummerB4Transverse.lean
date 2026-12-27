import Ricci5.KummerB4Leaf

/-! # Fibre divergence, the TT identities and the differentiated normal trace -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]

namespace Jet
variable (G : Jet (Space X)) (b : Sharp X) (a : Frame X ι)

def gd (t : Space X) : Form X := slot2 x y => G.d t (up x) (up y)
def SD (t : Space X) : Form X := slot2 x y => G.dd t axis (up x) (up y)
def square : Form X := slot2 x y => G.S x (b (G.S y))
def covS : Tri X ℝ :=
  slot3 u x z => G.DS u x z - G.S (christ b G.leaf.d u x) z - G.S x (christ b G.leaf.d u z)

structure TT : Prop where
  trace : a.trace b G.S = 0
  preserve : ∀ t, a.trace b (G.SD t) + a.trace (derivInv b (G.gd t)) G.S = 0
  div : ∀ z, ∑ i, G.covS b (b (a.l i)) (a.e i) z = 0

variable {G b a}
theorem TT.normal_trace (h : G.TT b a) : a.trace b G.Q = a.trace b (G.square b) := by
  have t : a.trace b G.Q + a.trace (derivInv b G.S) G.S = 0 := h.preserve axis
  rw [←sub_eq_zero]
  simpa only [Frame.trace,square,bundle2_apply,derivInv_apply,map_neg,
    Finset.sum_neg_distrib,sub_eq_add_neg] using t
end Jet

end Ricci5.Kummer.Residual
