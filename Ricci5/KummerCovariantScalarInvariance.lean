import Ricci5.KummerCovariantScalarBounds

/-! # Intrinsic tests for a trace and a contracted one-form -/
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

theorem trace_bound (a : Frame X ι) (m : V.Metric R) {M : ℝ}
    (h : Small V.val A M) : |a.trace R A| ≤ M * ∑ i, a.l i (a.e i) := by
  obtain ⟨b,e⟩ := ortho m
  have t : b.trace R V.val = ∑ i, a.l i (a.e i) := by
    rw [b.independent a]
    exact Finset.sum_congr rfl fun i _ => by rw [m.base,m.right]
  rw [←t,a.independent b,Frame.trace,Frame.trace,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [e i]
  exact diagonal m h _

variable {W : Jet X} {S : Sharp X} {C : Form X} {L : X ≃L[ℝ] X}
    (m : V.Metric R) (n : W.Metric S)
    (e : ∀ x y, V.val x y = W.val (L x) (L y)) (h : ∀ x y, A x y = C (L x) (L y))

def move (L : X ≃L[ℝ] X) : Change X := ⟨L,0,0,by simp,by simp,by simp⟩

include m n e
omit [FiniteDimensional ℝ X]

theorem raised {u v : Dual X} (k : ∀ x, u x = v (L x)) : L (R u) = S v := by
  apply n.ext
  intro y
  obtain ⟨y,rfl⟩ := L.surjective y
  rw [←e,m.right,n.right,k]

include h
theorem invariant (a : Frame X ι) : a.trace R A = a.trace S C := by
  rw [a.independent ((move L).moved a) S,Frame.trace,Frame.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,raised m n e (u:=a.l i) (v:=(move L).covector (a.l i))
    (fun x => ((move L).covector_apply (a.l i) x).symm)]
  rfl

theorem contracted {x : X} (l : L x = x) : A x (R (A x)) = C x (S (C x)) := by
  rw [h,l,raised m n e (u:=A x) (v:=C x) (fun y => by rw [h,l])]

end Ricci5.CovariantScalar
