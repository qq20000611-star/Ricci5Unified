import Ricci5.KummerOuterRay

/-! # Full control rank at every nonintegral exterior weight -/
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

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

def drive (h : Aligned A) (T a : ℝ) (e : s*s=1) (d : Key n s → ℝ) (z : Y) :=
  ∑ p, d p * control h T a e p z

theorem drive_spec (h : Aligned A) (T a : ℝ) (e : s*s=1) (d : Key n s → ℝ) :
    Wave (periods A) (drive h T a e d) ∧ Symmetric s (drive h T a e d) ∧
    ∀ x, drive h T a e d (T,x) = synthesis A a d x := by
  let f := fun p z => d p * control h T a e p z
  refine ⟨Wave.sum (f:=f) (fun p => (control_spec h T a e p).1.scale (d p)) _,
    Symmetric.sum (f:=f) (fun p => (control_spec h T a e p).2.1.scale (d p)) _,?_⟩
  intro x
  exact Finset.sum_congr rfl fun p _ =>
    congrArg (d p * ·) ((control_spec h T a e p).2.2 x)

theorem drive_rank (h : Aligned A) (e : s*s=1) (d : Key n s → ℝ)
    (v : a ∈ Set.Ioo 0 Real.pi) (b : (n:ℝ) < c)
    (q : TerminalBound A a c M (fun x => drive h T a e d (T,x))) : d = 0 := by
  have j : (fun x => drive h T a e d (T,x)) = synthesis A a d := funext (drive_spec h T a e d).2.2
  rw [j] at q
  exact independent d v (q.flat h b)

theorem drive_linear (h : Aligned A) (T a : ℝ) (e : s*s=1) :
    ∃ L : (Key n s → ℝ) →ₗ[ℝ] Field, ∀ d, L d = drive h T a e d := by
  refine ⟨{ toFun := drive h T a e
            map_add' := ?_
            map_smul' := ?_ },fun _ => rfl⟩
  · intro d f; funext z; simp [drive,add_mul,Finset.sum_add_distrib]
  intro t d; funext z; simp [drive,mul_assoc,Finset.mul_sum]

end Ricci5.Outer
