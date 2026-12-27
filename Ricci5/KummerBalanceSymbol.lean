import Ricci5.KummerBalanceRecord

/-! # Koszul connection from first jets of the inverse coefficients -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual Kummer.AxisHeat
open HeatJet (Row Square form)
open Bochner hiding christ
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g f : Jet V} {b d : Sharp V} {dt : Form V} {A : Square}
  {a : Frame V Ix} {B : Ix → Ix → HeatJet.Jet A} {p q : Row} {i j k : Ix} {w : V} {D : V → V}

namespace Record
variable (r : Record a g b dt B)
include r

omit [FiniteDimensional ℝ V] in
theorem derivative (i j : Ix) (v : V) :
    (∑ k, components a v k * (B i j).d k) =
      -g.d v (b (a.l i)) (b (a.l j)) := by
  conv_rhs => rw [←a.expand v]
  simp only [r.diff,components,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,mul_neg,
    Finset.sum_neg_distrib]

omit [FiniteDimensional ℝ V] in
theorem at_grad (p : Row) (i j : Ix) :
    atGrad B p i j = -g.d (raised a b p) (b (a.l i)) (b (a.l j)) := by
  unfold atGrad
  simp_rw [show gradient A p = _ from r.symbol ▸ grad_eq a b p]
  exact r.derivative _ _ _

omit [FiniteDimensional ℝ V] in
theorem off (p : Row) (i j : Ix) :
    Bochner.slot B p i j = -g.d (b (a.l j)) (b (a.l i)) (raised a b p) := by
  have e : A j = components a (b (a.l j)) := r.symbol ▸ co_row r.metric a _
  simp only [Bochner.slot,e,r.derivative,neg_mul,Finset.sum_neg_distrib,against]

theorem koszul (p : Row) (i j : Ix) :
    Bochner.christ B p i j =
    raise (co a b) (bilinear a (-last g (raised a b p))) i j := by
  rw [Bochner.christ,r.off,r.off,r.at_grad,raise_eq r.metric,neg_apply,neg_apply,last_eq r.metric,
    r.metric.base,r.metric.lower]
  ring

theorem connection (h : invertible A) (p : Row) :
    lower B p = bilinear a (-last g (raised a b p)) := by
  have e : Bochner.christ B p = raise A (bilinear a (-last g (raised a b p))) := by
    funext i j
    exact (r.koszul p i j).trans (by rw [←r.symbol])
  rw [lower,e,raise_cancel (mul_eq_one_comm.mp (inv_ok h))]

end Record

end Ricci5.Balance
