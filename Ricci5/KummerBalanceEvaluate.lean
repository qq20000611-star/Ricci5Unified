import Ricci5.KummerBalanceTest

/-! # Evaluation intertwines the material slots with the heat jet algebra -/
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

namespace Data
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (a : Frame V Ix) (A : Square) (b : Sharp V) (u : Data V (Lin V W))
  (v : Data V V) (l : Dual W)

theorem evaluate (h : A = co a b) :
    (u.apply v).take a A b l =
      ∑ k, u.take a A b (project l (a.e k)) * v.take a A b (a.l k) := by
  have e (x : V) (F : Lin V W) : project l x F = l (F x) := rfl
  apply HeatJet.Jet.ext
  · simp only [take,apply,HeatJet.Jet.sum_v,HeatJet.Jet.mul_v,e,expansion]
  · ext i
    simp only [take,apply,HeatJet.Jet.sum_d,HeatJet.Jet.mul_d_apply,e,bundle_apply,map_add,
      Finset.sum_add_distrib,expansion]
  simp only [HeatJet.Jet.sum_op,HeatJet.Jet.mul_op,Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have p (k : Ix) :
      HeatJet.pairing A (u.take a A b (project l (a.e k))).d (v.take a A b (a.l k)).d =
      _ := (congrArg (fun s => HeatJet.pairing s (u.take a A b (project l (a.e k))).d
        (v.take a A b (a.l k)).d) h).trans (cross a A b u v l k)
  simp_rw [p]
  simp only [take,apply,e,bundle2_apply,map_add,mul_sub,sub_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,expansion]
  have sum (D : Ix → Lin V W) (H : Ix → V) :
      ∑ k, ∑ i, l (D i (a.e k)) * a.l k (H i) = ∑ i, l (D i (H i)) := by
    rw [Finset.sum_comm]
    simp_rw [expansion]
  simp_rw [sum]
  ring

end Data

end Ricci5.Balance
