import Ricci5.KummerBalanceSymbol

/-! # Bochner reaction in the components of a covariant reference jet -/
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

theorem reaction (h : invertible A) (p q : Row) :
    Bochner.inner A (lower B p) (lower B q) =
    form (fun i j => tensor a b (last g (b (a.l i))) (last g (b (a.l j)))) p q := by
  rw [r.connection h,r.connection h,r.symbol,contract r.metric]
  simp only [two_forms a r.metric,neg_apply,neg_mul,mul_neg,neg_neg,last_eq r.metric,
    raised,dualize,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,r.metric.right,form]
  conv_lhs =>
    arg 2; ext i; arg 2; ext j
    rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  have reorder (F : Ix → Ix → Ix → Ix → ℝ) :
      ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
    have u := Finset.sum_comm (s:=(Finset.univ : Finset (Ix × Ix))) (t:=Finset.univ)
      (f:=fun i (j : Ix × Ix) => F i.1 i.2 j.1 j.2)
    simpa only [Fintype.sum_prod_type] using u
  rw [reorder]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem actual (w : V) (i j : Ix) :
    HeatJet.Jet.act (components a w) (B i j) =
    -dt (b (a.l i)) (b (a.l j)) - reduced a g b (b (a.l i)) (b (a.l j)) +
      g.d w (b (a.l i)) (b (a.l j)) -
      2 * tensor a b (last g (b (a.l i))) (last g (b (a.l j))) := by
  rw [HeatJet.Jet.act,r.op,operation,r.derivative,formula a r.metric]
  ring

end Record

end Ricci5.Balance
