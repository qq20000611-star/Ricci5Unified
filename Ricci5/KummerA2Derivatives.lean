import Ricci5.KummerA2Dominant
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Iterated derivatives of the normalized kernels -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def pd (i : Dir) (f : Field) (z : Y) := fderiv ℝ f z (dir i)
def jet (f : Field) : Word → Field
  | [] => f
  | i::w => pd i (jet f w)

@[simp] theorem jet_nil (f : Field) : jet f [] = f := rfl
@[simp] theorem jet_cons (f : Field) (i w) : jet f (i::w) = pd i (jet f w) := rfl

theorem jet_append (f : Field) (u v : Word) : jet f (u++v) = jet (jet f v) u := by
  induction u <;> simp_all

variable {f : Field}
theorem smooth_pd (h : ContDiff ℝ ∞ f) (i : Dir) : ContDiff ℝ ∞ (pd i f) :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem smooth_jet (h : ContDiff ℝ ∞ f) (w : Word) : ContDiff ℝ ∞ (jet f w) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact smooth_pd ih i

theorem line_diff (p v : Y) (s : ℝ) : HasDerivAt (line p v) v s := by
  simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const v).const_add p

theorem pd_diff (h : ContDiff ℝ ∞ f) (i : Dir) (p : Y) (s : ℝ) :
    HasDerivAt (fun u => f (line p (dir i) u)) (pd i f (line p (dir i) s)) s :=
  ((h.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s (line_diff _ _ s)

theorem pd_eq {p : Y} {a : ℝ} {i : Dir} (h : ContDiff ℝ ∞ f)
    (u : HasDerivAt (fun s => f (line p (dir i) s)) a 0) : pd i f p = a := by
  simpa only [line_zero] using (pd_diff h i p 0).unique u

theorem pd_twice (h : ContDiff ℝ ∞ f) (i j : Dir) (z : Y) :
    pd i (pd j f) z = fderiv ℝ (fderiv ℝ f) z (dir i) (dir j) := by
  have h₁ := ((h.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have e := (h₁.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (dir j) z)).fderiv
  unfold pd
  rw [e]
  simp

theorem pd_comm (h : ContDiff ℝ ∞ f) (i j : Dir) :
    pd i (pd j f) = pd j (pd i f) := by
  funext z
  rw [pd_twice h,pd_twice h]
  exact h.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem pd_jet (h : ContDiff ℝ ∞ f) (i : Dir) (w : Word) :
    pd i (jet f w) = jet (pd i f) w := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [jet_cons,jet_cons,pd_comm (smooth_jet h w),ih]

structure Kernel (f : Field) : Prop where
  smooth : ContDiff ℝ ∞ f
  rapid : ∀ w, Rapid (jet f w)

theorem compact_kernel (h : ContDiff ℝ ∞ f) (k : HasCompactSupport f) : Kernel f := by
  refine ⟨h,fun w => compact_rapid (smooth_jet h w).continuous ?_⟩
  induction w with
  | nil => exact k
  | cons i w ih => exact ih.fderiv_apply ℝ (dir i)

end Ricci5.Kummer.AxisHeat
