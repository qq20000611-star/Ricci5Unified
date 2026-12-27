import Ricci5.KummerParametrixSource

/-! # A contraction on the bounded ball of a whole array of sources -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

variable {I : Type*} {f g l : I → Field} {A : (I → Field) → I → Field}

structure Contraction (T α M : ℝ) (A : (I → Field) → I → Field) : Prop where
  base : Source T α M (A 0)
  lip : ∀ ⦃f g K⦄, Source T α (2*M) f → Source T α (2*M) g →
    Source T α K (f-g) → Source T α (K/2) (A f-A g)

namespace Contraction
variable (c : Contraction T α M A) (k : Fraction α)
include c k

theorem zero : Source T α (2*M) (0 : I → Field) :=
  (Source.zero T k).mono (by linarith [c.base.nn])

theorem maps (h : Source T α (2*M) f) : Source T α (2*M) (A f) := by
  have t := c.lip h (c.zero k) (K:=2*M) (by simpa using h)
  simpa only [sub_add_cancel,show 2*M/2+M=2*M by ring] using t.add c.base

theorem steps (n : ℕ) : Source T α (2*M) (A^[n] 0) ∧
    Source T α (scale M n) (A^[n+1] 0 - A^[n] 0) := by
  induction n with
  | zero => exact ⟨c.zero k,by simpa using c.base⟩
  | succ n ih =>
    have u : Source T α (2*M) (A^[n+1] 0) := by
      rw [Function.iterate_succ_apply']; exact c.maps k ih.1
    refine ⟨u,?_⟩
    have e := c.lip u ih.1 ih.2
    simpa only [Function.iterate_succ_apply',scale_succ] using e

omit k in
theorem unique (h : Source T α (2*M) f) (j : Source T α (2*M) g)
    (a : A f = f) (b : A g = g) : f = g := by
  have s (n) : Source T α (scale (2*M+2*M) n) (f-g) := by
    induction n with
    | zero => simpa using h.sub j
    | succ n ih =>
      rw [scale_succ]
      simpa only [a,b] using c.lip h j ih
  funext i z
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
    (scale_lim _) (Eventually.of_forall fun n => ((s n).valid i).bound z)))

theorem fixed :
    ∃! f, Source T α (2*M) f ∧ A f = f := by
  obtain ⟨f,h,a⟩ := Source.limit k c.base.nn (X:=fun n => A^[n] 0) rfl
    (fun n => (c.steps k n).2)
  have p (n) := c.lip h (c.steps k n).1 (a n)
  have w : A f = f := by
    funext i z
    have e (n : ℕ) : |A f i z - f i z| ≤ 2*scale M n := by
      have v := ((p n).valid i).bound z
      have t := ((a (n+1)).valid i).bound z
      simp only [Pi.sub_apply,Function.iterate_succ_apply',scale_succ] at v t
      apply (abs_sub_le _ (A (A^[n] 0) i z) _).trans
      rw [abs_sub_comm _ (f i z)]
      linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa only [mul_zero] using (scale_lim M).const_mul 2 :
        Tendsto (fun n => 2*scale M n) atTop (𝓝 0)) (Eventually.of_forall e)))
  exact ⟨f,⟨h,w⟩,fun g j => c.unique j.1 h j.2 w⟩

end Contraction

end Ricci5.Parametrix
