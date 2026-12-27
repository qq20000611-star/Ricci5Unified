import Ricci5.KummerBalanceGauge

/-! # Expansion of the reduced Ricci operator prior to the last trace -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {g f : Jet V} {b d : Sharp V}
  (a : Frame V ι) (m : g.Metric b) (x y : V)

def skew (g : Jet V) (x y e u : V) :=
  (g.dd y e u x - g.dd y u e x + g.dd x u e y - g.dd x e u y) / 2

include m
theorem expand (e u : V) :
    term g b x y e u =
      - g.dd e u x y + skew g x y e u +
      2 * first g y e (b (first g x u)) +
      last g y e (b (g.d x u)) + last g x e (b (g.d y u)) := by
  have p (x y : V) : first g y e (b (first g x u)) =
      g.val (christ b g.d x u) (christ b g.d e y) := by
    rw [m.symmetry e y,m.base]
    change koszul g.d y e (christ b g.d x u) = g.val (b (koszul g.d y e)) _
    rw [m.right]
  rw [term,p,skew,derivInv_apply,derivInv_apply,m.left,map_neg,map_neg,
    map_add,map_neg,add_apply,neg_apply,m.base x (_+_),map_add,map_neg,add_apply,
    neg_apply,m.lowerR,m.lowerD,m.lowerD,m.base (christ b g.d e u) (christ b g.d x y),
    m.lower x y (christ b g.d e u),last_eq m,last_eq m,m.base y (christ _ _ e _),
    m.base x (christ _ _ e _)]
  simp only [m.commute,m.second,m.first]
  ring

end Ricci5.Balance
