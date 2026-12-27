import Ricci5.KummerCapLimitSystem

/-! # Parallel differentiation of a metric trace in a fixed frame -/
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

def trace (a : Frame X ι) (B : X → Sharp X) (F : X → Form X) (p : X) :=
  a.trace (B p) (F p)

def hess0 (g : X → Form X) (B : X → Sharp X) (f : X → ℝ) (p u v : X) :=
  fderiv ℝ (fderiv ℝ f) p u v - fderiv ℝ f p (lc g B p u v)

def lap (a : Frame X ι) (g : X → Form X) (B : X → Sharp X) (f : X → ℝ) (p : X) :=
  ∑ i, hess0 g B f p (a.e i) (B p (a.l i))

omit [FiniteDimensional ℝ X] in
theorem regular (a : Frame X ι) (l : ContDiff ℝ 2 B) (d : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (trace a B F) := by
  unfold trace Frame.trace
  fun_prop

theorem differentiate (a : Frame X ι) (m : Regular g B x)
    (d : HasDerivAt (fun t => F (ray x y t)) A 0) :
    HasDerivAt (fun t => trace a B F (ray x y t))
      (a.trace (B x) (A - slotsD (F x) (lc g B x y))) 0 := by
  have q i := (evald d (a.e i)).clm_apply (evald (m.inverse y) (a.l i))
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => q i)
  simp only [ray_zero,Finset.sum_add_distrib] at h
  have s := m.metric.trace_parallel a y (F x)
  change a.trace (derivInv (B x) (fderiv ℝ g x y)) (F x) = _ at s
  have e := s
  unfold Frame.trace at e
  rw [e] at h
  have k : a.trace (B x) (A - slotsD (F x) (lc g B x y)) =
      (∑ i, A (a.e i) (B x (a.l i))) + a.trace (derivInv (B x) (fderiv ℝ g x y)) (F x) := by
    rw [s]
    simp only [Frame.trace,sub_apply,slotsD_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      lc,spatial,Jet.d]
    ring
  rw [k,s]
  exact h

end Ricci5.CovariantScalar
