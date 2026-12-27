import Ricci5.KummerBalanceData

/-! # Frame expansion for a product of two vector-valued slots -/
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

omit [FiniteDimensional ℝ V] in
theorem expansion (F : Lin V W) (x : V) :
    (∑ k, l (F (a.e k)) * a.l k x) = l (F x) := by
  conv_rhs => rw [←a.expand x]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

omit [FiniteDimensional ℝ V] in
theorem mixed (u v : Dual V) :
    HeatJet.pairing (co a b) (fun i => u (a.e i)) (fun i => v (a.e i)) =
    ∑ i, (u (a.e i)*v (b (a.l i)) + u (b (a.l i))*v (a.e i)) := by
  simp only [HeatJet.pairing,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [←a.expand (b (a.l i))]
    simp only [co,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [←a.expand (b (a.l i))]
  simp only [co,map_sum,map_smul,smul_eq_mul,Finset.sum_mul]

omit [FiniteDimensional ℝ V] in
theorem cross (k : Ix) :
    HeatJet.pairing (co a b) (u.take a A b (project l (a.e k))).d
      (v.take a A b (a.l k)).d =
      ∑ i, (l (u.d (a.e i) (a.e k)) * a.l k (v.d (b (a.l i))) +
        l (u.d (b (a.l i)) (a.e k)) * a.l k (v.d (a.e i))) :=
  mixed a b ((project l (a.e k)).comp u.d) ((a.l k).comp v.d)

end Data

end Ricci5.Balance
