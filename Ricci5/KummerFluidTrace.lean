import Ricci5.KummerFluidMatrix

/-! # Double metric contraction in the five-dimensional coordinate frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Fluid

open Kummer.Residual (Form Jet Sharp spatial Frame Pullback Regular ricci ricciForm)
open Kummer.AxisHeat (Ix)
open Canvas (Room frame recenter)
open BaseMetric (tangent)
open LocalMetric Matrix
variable {g h : MetricField} {φ : Space5 → Space5} {x : Space5} {p : Room} {o : ℝ}

open LocalMetric.ShiftedSlice.Bochner

theorem trace_sum (H R : MetricMatrix) (s : ∀ i j, H i j = H j i) :
    (∑ i, ∑ j, ∑ k, ∑ l, H k i * (H l j * R l k) * R j i) = gradSquare H R := by
  simp only [gradSquare,contract,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  rw [s l j]
  ring

theorem contraction (G : Jet Room) (B : Sharp Room) (H R : MetricMatrix)
    (s : ∀ i j, H i j = H j i)
    (a : ∀ k i, frame.l k (B (frame.l i)) = H k i)
    (b : ∀ l k, ricciForm frame G B (frame.e k) (frame.e l) = R l k) :
    norm frame G B = gradSquare H R := by
  rw [←trace_sum H R s]
  change (∑ i, ∑ j, ricciForm frame G B (B (frame.l i)) (B (frame.l j)) *
    ricciForm frame G B (frame.e i) (frame.e j)) = _
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [←frame.expand (B (frame.l i)),←frame.expand (B (frame.l j))]
  simp only [a,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,b,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Ricci5.Fluid
