import Ricci5.KummerBalanceInverse

/-! # Recognition of the coordinate inverse by a finite matrix identity -/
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

def lit (A : Square) (c : ℝ) : HeatJet.Jet A := ⟨c,0,0⟩

def chart (a : Frame V Ix) (A : Square) (g : Jet V) (dt : Form V) (b : Sharp V) :=
  fun i j => cov a A g dt b (a.e i) (a.e j)

omit [FiniteDimensional ℝ V] in
theorem cov_expand (a : Frame V Ix) (A : Square) (g : Jet V) (dt : Form V)
    (b : Sharp V) (x y : V) :
    cov a A g dt b x y = ∑ j, cov a A g dt b x (a.e j) * lit A (a.l j y) := by
  conv_lhs => rw [←a.expand y]
  apply HeatJet.Jet.ext
  · simp only [cov,lit,HeatJet.Jet.sum_v,HeatJet.Jet.mul_v,map_sum,map_smul,smul_eq_mul,mul_comm]
  · ext k
    simp only [cov,lit,HeatJet.Jet.sum_d,HeatJet.Jet.mul_d_apply,map_sum,map_smul,smul_eq_mul,
      Pi.zero_apply,zero_mul,add_zero,mul_comm]
  simp only [cov,lit,HeatJet.Jet.sum_op,HeatJet.Jet.mul_op,map_sum,map_smul,smul_eq_mul,
    flatLap,HeatJet.pairing,Pi.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero,zero_add,
    sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [FiniteDimensional ℝ V] in
theorem of_mat (c : IsBasis a) (m : g.Metric b) (s : A = co a b)
    (u : Matrix.of B * Matrix.of (chart a A g dt b) = (1 : Matrix Ix Ix (HeatJet.Jet A))) :
    Product a g b dt B := by
  refine ⟨c,m,s,fun i x => ?_⟩
  simp_rw [cov_expand a A g dt b (a.e _) x,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul]
  have h (j : Ix) : (∑ k, B i k * cov a A g dt b (a.e k) (a.e j)) =
      if i=j then 1 else 0 := by
    simpa only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply,chart] using
      congrArg (fun w => w i j) u
  simp_rw [h]
  simp [lit]

end Ricci5.Balance
