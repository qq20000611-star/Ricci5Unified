import Ricci5.KummerCovariantScalarNorm

/-! # Bochner inequality for the contraction with a parallel vector -/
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

theorem square (a : Frame X ι) (m : V.Metric R) (D : Tri X ℝ) (e : X) :
    0 ≤ ∑ i, D (a.e i) e (R (D (R (a.l i)) e)) := by
  let A : Form X := slot2 x y => D x e (R (D y e))
  exact positive a m (A:=A) (fun _ => nonneg m _)

theorem bochner (a : Frame X ι) (m : ∀ p, Regular g B p) (d : ContDiff ℝ 2 F)
    {e : X} (h : ∀ p y, lc g B p y e = 0) (x : X) :
    2 * rough a (spatial g x) (B x) (spatial F x) e (B x (F x e)) ≤
      lap a g B (normSq B F e) x := by
  let D := grad (lc g B x) (spatial F x)
  simp only [lap,hess_norm m d h,Finset.sum_add_distrib,←Finset.mul_sum]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (square a (m x).metric D e))

theorem heat_trace (a : Frame X ι) (m : ∀ p, Regular g B p) (d : ContDiff ℝ 2 F)
    (s : ∀ p x y, F p x y = F p y x) (x : X) :
    lap a g B (trace a B F) x =
      ∑ i, lich a (spatial g x) (B x) (spatial F x) (a.e i) (B x (a.l i)) := by
  rw [lap_trace a m d,contraction a (m x).metric
    (spatial_sym d.contDiffAt (Eventually.of_forall s))]

end Ricci5.CovariantScalar
