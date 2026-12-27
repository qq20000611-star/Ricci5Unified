import Ricci5.KummerBalanceExpand

/-! # Flat Ricci–DeTurck tensor in inverse metric form -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {g f : Jet V} {b d : Sharp V}
  (a : Frame V ι) (m : g.Metric b) (x y : V)

include m
theorem skew_zero : (∑ i, skew g x y (a.e i) (b (a.l i))) = 0 := by
  let F : Form V := bundle2 (skew g x y)
    (by unfold skew; slots) (by unfold skew; slots) (by unfold skew; slots) (by unfold skew; slots)
  have h : ∀ u v, F u v = - F v u := by
    intro u v
    change skew g x y u v = -skew g x y v u
    unfold skew
    ring
  have c := a.flip_trace m F
  simp_rw [h (b _)] at c
  rw [Finset.sum_neg_distrib,Frame.trace] at c
  change (∑ i, F (a.e i) (b (a.l i))) = 0
  linarith

theorem formula :
    reduced a g b x y =
      -flatLap a b g x y + 2*tensor a b (slope g x) (slope g y) -
       2*tensor a b (last g x) (last g y) := by
  rw [contracted a m]
  simp_rw [expand m x y]
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,skew_zero a m]
  have t := exchange a m x y
  rw [tensor_symm a m (first g x) (first g y)] at t
  unfold flatLap tensor
  unfold tensor at t
  linear_combination t

end Ricci5.Balance
