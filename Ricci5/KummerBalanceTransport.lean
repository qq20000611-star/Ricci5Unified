import Ricci5.KummerBalanceReaction

/-! # Weighted drift differentiation for a moving coordinate frame -/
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

def rate (a : Frame V Ix) (D : V → V) : Square := fun i j => a.l j (D (a.e i))

def LinearAt (a : Frame V Ix) (D : V → V) :=
  ∀ v, ∑ i, a.l i v • D (a.e i) = D v

omit [FiniteDimensional ℝ V] in
theorem LinearAt.of_linear (a : Frame V Ix) (L : Lin V V) : LinearAt a L := by
  intro v
  rw [← show L (∑ i, a.l i v • a.e i) = L v by rw [a.expand]]
  simp only [map_sum,map_smul]

omit [FiniteDimensional ℝ V] in
theorem LinearAt.sub {D' : V → V} (s : LinearAt a D) (t : LinearAt a D') :
    LinearAt a (D-D') := by
  intro v
  simp only [Pi.sub_apply,smul_sub,Finset.sum_sub_distrib,s v,t v]

theorem linear_trace (a : Frame V Ix) (g f : Jet V) (b d : Sharp V) :
    LinearAt a (traceRate a g b f d) := by
  intro v
  conv_rhs => rw [←a.expand v]
  simp only [traceRate,Frame.trace,derivInv_apply,map_sum,sum_apply,map_smul,smul_apply,Finset.smul_sum,
    smul_add,Finset.sum_add_distrib,Finset.sum_neg_distrib,map_neg,smul_neg]
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun i j => a.l i v • christ d f.d (a.e j) (b (g.d (a.e i) (b (a.l j)))))]

omit [FiniteDimensional ℝ V] in
theorem derivative_pair (m : g.Metric b) (s : LinearAt a D) (p q : Row) :
    form (co a b) (driftD (rate a D) p) q =
      form (fun i j => g.val (D (b (a.l j))) (b (a.l i))) p q := by
  have r (i j : Ix) : g.val (D (b (a.l j))) (b (a.l i)) =
      ∑ k, co a b k j * rate a D k i := by
    rw [m.base,m.right,←s (b (a.l j))]
    simp only [co,rate,map_sum,map_smul,smul_eq_mul]
  simp only [form,r,driftD,Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    arg 2; ext k
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Ricci5.Balance
