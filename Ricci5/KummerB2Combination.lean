import Ricci5.KummerB2Linearity

/-! # All constant linear combinations of the exact modes remain TT and in the kernel -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

open Local
variable {g T U : X → Mx} {x : X}

theorem transverse_add (a : TTKernel g T x) (b : TTKernel g U x) (t : ℝ) :
    fibreDiv g (T+t • U) x = 0 := by
  have e : fibreDiv g (T+t • U) x = fibreDiv g T x + t • fibreDiv g U x := by
    funext j
    have u := nabla_add (g:=g) (x:=x) (T:=T) (U:=U) t
      (fun k l => (a.smooth k l).differentiableAt (by simp))
      (fun k l => (b.smooth k l).differentiableAt (by simp))
    simp only [fibreDiv,u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      mul_add,mul_left_comm _ t,Finset.sum_add_distrib,Finset.mul_sum]
  rw [e,a.transverse,b.transverse,smul_zero,add_zero]

namespace TTKernel
variable [FlatShape]

theorem zero (h : RegularAt g x) : TTKernel g 0 x := by
  refine ⟨fun _ _ => contDiffAt_const,by simp,by simp [fibreTrace],?_,exists_normal h,?_⟩
  · funext j
    simp [fibreDiv,nablaTensor]
  · intro F _
    rw [show pb F 0 = 0 by funext y; simp [pb]]
    exact Lich.zero _ _

theorem add (a : TTKernel g T x) (b : TTKernel g U x) (t : ℝ) :
    TTKernel g (T+t • U) x := by
  refine ⟨fun i j => (a.smooth i j).add ((b.smooth i j).const_smul t),?_,?_,
    transverse_add a b t,a.kernel.frame,?_⟩
  · rw [Pi.add_apply,Pi.smul_apply,Matrix.transpose_add,Matrix.transpose_smul,
      a.symmetric,b.symmetric]
  · simp only [fibreTrace,Pi.add_apply,Pi.smul_apply,Matrix.mul_add,Matrix.mul_smul,
      Matrix.trace_add,Matrix.trace_smul]
    change fibreTrace g T x + t • fibreTrace g U x = _
    rw [a.trace,b.trace,smul_zero,add_zero]
  intro F c
  have d := c.smooth.self_of_nhds.of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)
  have u (S : X → Mx) (r : TTKernel g S x) : MatC 2 (pb F S) 0 :=
    MatC.pb_at (by rw [c.center]; exact fun i j => (r.smooth i j).of_le (by simp)) d
  have e : pb F (T+t • U) = pb F T + t • pb F U := by
    funext y
    simp [pb,Matrix.mul_add,Matrix.add_mul]
  rw [e]
  exact Lich.add t c.normal.reg (u T a) (u U b) (a.kernel.all F c) (b.kernel.all F c)

theorem sum {α : Type*} (h : RegularAt g x) {T : α → X → Mx}
    (k : ∀ l, TTKernel g (T l) x) (s : Finset α) (r : α → ℝ) :
    TTKernel g (∑ l ∈ s, r l • T l) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero h
  | @insert i s a ih =>
    rw [Finset.sum_insert a,add_comm]
    exact ih.add (k i) _

end TTKernel
end Ricci5.Kummer.AxialGauge
