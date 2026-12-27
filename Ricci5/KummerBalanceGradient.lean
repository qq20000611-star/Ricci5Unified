import Ricci5.KummerBalanceProduct

/-! # Quadratic correction in the inverse product rule -/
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

namespace Product
variable (r : Product a g b dt B)
include r

omit [FiniteDimensional ℝ V] in
theorem gradient_term (x y : V) (i : Ix) :
    (∑ j, (A i j + A j i) * g.d (a.e j) x y) = 2 * g.d (b (a.l i)) x y := by
  have t (j : Ix) : A i j + A j i = 2 * a.l j (b (a.l i)) := by
    rw [r.symbol,co_symm r.metric a i j,two_mul]; rfl
  conv_rhs => rw [←a.expand (b (a.l i))]
  simp only [t,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

omit [FiniteDimensional ℝ V] in
theorem pair (i : Ix) (y : V) :
    (∑ j, HeatJet.pairing A (B i j).d (cov a A g dt b (a.e j) y).d) =
      -2 * tensor a b (slope g (b (a.l i))) (slope g y) := by
  simp_rw [HeatJet.pairing_comm A (B i _).d]
  simp only [HeatJet.pairing,cov,r.gradient_term,r.diff]
  rw [Finset.sum_comm,two_forms a r.metric,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  have u := r.metric.dual (g.d (a.e k) (b (a.l i))) (g.d (b (a.l k)) y)
  simp only [slope,ContinuousLinearMap.flip_apply,r.metric.first _ (a.e _) y,
    mul_assoc,←Finset.mul_sum,mul_neg,Finset.sum_neg_distrib,neg_mul]
  simp_rw [dual_sum]
  rw [u]

end Product

end Ricci5.Balance
