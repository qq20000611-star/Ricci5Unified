import Ricci5.KummerCovariantScalarHessian

/-! # Cancellation of the curvature terms under a metric trace -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CovariantScalar

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
   {ι : Type*} [Fintype ι] {g F H : X → Form X} {B : X → Sharp X}
   {x y z : X} {f : X → ℝ} {r t : ℝ} {A : Form X} {R : Sharp X} {V : Jet X}
   {a : Frame X ι}

variable {W : Jet X}

theorem rm (a : Frame X ι) (m : V.Metric R) (h : W.Sym) :
    (∑ i, rmAct a V R W (a.e i) (R (a.l i))) =
      ∑ i, ricci a V R (a.e i) (R (W.val (R (a.l i)))) := by
  unfold rmAct
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←neg_inj,ricci_contraction a m W (a.e i) (R (a.l i)) |>.symm,
      ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [skew₁,map_neg,neg_apply,neg_neg,h.base]

theorem flip (a : Frame X ι) (m : V.Metric R) (h : W.Sym) :
    (∑ i, rmAct a V R W (R (a.l i)) (a.e i)) =
      ∑ i, ricci a V R (R (a.l i)) (R (W.val (a.e i))) := by
  let u : Frame X ι :=
    ⟨fun i => R (a.l i),fun i => V.val (a.e i), fun x => by
      simp only [m.base _ x,←map_smul,←map_sum,expand_dual,m.left]⟩
  have b (x : X) (y : X) := Green.curvature_same (g:=V) (b:=R) u a W x y
  have c (x : X) (y : X) := Green.ric_same (g:=V) (b:=R) u a x y
  have d := rm u m h
  simp only [b,c] at d
  simpa only [u,m.left] using d

theorem contraction (a : Frame X ι) (m : V.Metric R) (h : W.Sym) :
    (∑ i, lich a V R W (a.e i) (R (a.l i))) =
      ∑ i, rough a V R W (a.e i) (R (a.l i)) := by
  simp only [lich,Finset.sum_sub_distrib,Finset.sum_add_distrib,rm a m h,flip a m h]
  ring

end Ricci5.CovariantScalar
