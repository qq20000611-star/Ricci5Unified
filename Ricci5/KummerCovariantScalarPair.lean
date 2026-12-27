import Ricci5.KummerCovariantScalarOrtho

/-! # Derivative of the inner product of two covector fields -/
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

def normSq (B : X → Sharp X) (F : X → Form X) (e p : X) := F p e (B p (F p e))

theorem pairing (m : Regular g B x) {u v : ℝ → Dual X} {α β : Dual X}
    (a : HasDerivAt u α 0) (b : HasDerivAt v β 0) (y : X) :
    HasDerivAt (fun t => u t (B (ray x y t) (v t)))
      (α (B x (v 0)) - u 0 (lc g B x y (B x (v 0))) +
       (β (B x (u 0)) - v 0 (lc g B x y (B x (u 0))))) 0 := by
  have d := a.clm_apply ((m.inverse y).clm_apply b)
  simp only [ray_zero] at d
  refine d.congr_deriv ?_
  change α (B x (v 0)) + u 0 (derivInv (B x) ((spatial g x).d y) (v 0) +
    B x β) = _
  rw [m.metric.inverse_parallel,map_add,map_sub,map_neg,m.metric.dual (u 0) β,
    m.metric.dual (u 0) ((v 0).comp _),ContinuousLinearMap.comp_apply]
  simp only [lc,spatial,Jet.d]
  ring

omit [FiniteDimensional ℝ X] in
theorem norm_regular (l : ContDiff ℝ 2 B) (d : ContDiff ℝ 2 F) (e : X) :
    ContDiff ℝ 2 (normSq B F e) := by
  unfold normSq
  fun_prop

omit [FiniteDimensional ℝ X] in
theorem zero (m : V.Metric R) {l : Dual X} (a : l (R l) ≤ 0) : l = 0 := by
  by_cases h : R l = 0
  · exact (m.right l).symm.trans (by rw [h,map_zero])
  have u := m.positive (R l) h
  rw [m.right] at u
  exact (not_le.mpr u a).elim

end Ricci5.CovariantScalar
