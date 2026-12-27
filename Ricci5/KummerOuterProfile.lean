import Ricci5.KummerOuterProbes

/-! # Polynomial caloric profiles with the prescribed reflection at the tip -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s : ℝ}

structure Profile (U : Tower) (T : ℝ) (n : ℕ) (s : ℝ) : Prop where
  along : Coherent U
  high : Truncated U T n
  heat : Caloric U T
  flip : JetRule inversion s U
  swap : ∀ {w l : Word}, w.Perm l → U w = U l

def profiles (T : ℝ) (n : ℕ) (s : ℝ) : Submodule ℝ Tower where
  carrier := {U | Profile U T n s}
  zero_mem' := by
    refine ⟨fun i w z => ?_,fun _ _ _ _ => rfl,?_,?_,fun _ => rfl⟩
    · exact hasDerivAt_const (0:ℝ) (0:ℝ)
    · intro w z _; simp
    · intro w z; simp
  add_mem' := by
    intro U V (a : Profile _ _ _ _) (b : Profile _ _ _ _)
    refine ⟨fun i w z => (a.along i w z).add (b.along i w z),?_,?_,a.flip.add b.flip,?_⟩
    · intro w e z h; simp [a.high w e z h,b.high w e z h]
    · intro w z h; simp [a.heat w z h,b.heat w z h,Finset.sum_add_distrib]
    · intro w l p; simp [a.swap p,b.swap p]
  smul_mem' := by
    intro c U (a : Profile _ _ _ _)
    refine ⟨fun i w z => (a.along i w z).const_mul c,?_,?_,?_,?_⟩
    · intro w e z h; simp [a.high w e z h]
    · intro w z h; simp [a.heat w z h,Finset.mul_sum]
    · intro w z; simp only [Pi.smul_apply, smul_eq_mul, a.flip w z,mul_left_comm c]
    · intro w l p; simp [a.swap p]

theorem Ancient.profile (r : Ancient T F) (f : Power F d c M) (h : c < n+1)
    (a : Transforms inversion s F) : Profile (lift 1 F) T n s := by
  refine ⟨lift_along one_pos r.order,r.truncated f h,r.caloric,?_,fun p => lift_perm p _ _⟩
  have j : Kummer.AxisHeat.Coherent (fun b => lift b F) := fun _ k w i => lift_along k r.order i w
  refine j.rule one_pos ?_
  rw [lift_value]
  intro z
  rw [approx,approx,(a.average 1 (G:=R) (fun y => by
    simp only [R,heat_apply,gaussian,argument,Motion.linear,inversion.A.norm_map])) z]
  ring

end Ricci5.Outer
