import Ricci5.KummerA1Base

/-! # Local derivative rules for scalar fields on coordinate neighbourhoods -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


abbrev X (i : Ix) := pd (some i)
abbrev Dt := pd none

theorem Smooth.restrict (f : Smooth D F) (j : D' ⊆ D) : Smooth D' F := fun _ e => f _ (j e)
theorem Smooth.diff (f : Smooth D F) {z : Y} (e : z ∈ D) : DifferentiableAt ℝ F z :=
  (f z e).differentiableAt (by simp)
theorem Smooth.partial (f : Smooth D F) (i : Dir) : Smooth D (pd i F) :=
  fun z e => ((f z e).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
theorem Smooth.word (f : Smooth D F) (w : Word) : Smooth D (jet F w) := by
  induction w with
  | nil => exact f
  | cons i w ih => exact ih.partial i

theorem Smooth.along (f : Smooth D F) (i : Dir) {z : Y} (e : z ∈ D) :
    HasDerivAt (fun s => F (line z (dir i) s)) (pd i F z) 0 := by
  have g : line z (dir i) 0 ∈ D := by simpa using e
  simpa only [Function.comp_def,line_zero,pd] using!
    (f.diff g).hasFDerivAt.comp_hasDerivAt 0 (line_diff _ _ 0)

theorem Smooth.read (f : Smooth D F) (i : Dir) {z : Y} (e : z ∈ D) {s : ℝ}
    (q : HasDerivAt (fun t => F (line z (dir i) t)) s 0) : pd i F z = s :=
  (f.along i e).unique q

theorem Smooth.second (f : Smooth D F) (i j : Dir) {z : Y} (x : z ∈ D) :
    pd i (pd j F) z = fderiv ℝ (fderiv ℝ F) z (dir i) (dir j) := by
  have h₁ := (((f z x).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have u := (h₁.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (dir j) z)).fderiv
  unfold pd; rw [u]; simp

theorem Smooth.swap (f : Smooth D F) (i j : Dir) {z : Y} (x : z ∈ D) :
    pd i (pd j F) z = pd j (pd i F) z := by
  rw [f.second _ _ x,f.second _ _ x]
  exact (f z x).isSymmSndFDerivAt (by simp) _ _

variable [OpenD D]

theorem near_eq (h : EqOn F G D) {z : Y} (e : z ∈ D) : F =ᶠ[𝓝 z] G := by
  filter_upwards [(domain_open D).mem_nhds e] with y q
  exact h q

theorem pd_congr (h : EqOn F G D) (i : Dir) : EqOn (pd i F) (pd i G) D := by
  intro z e
  unfold pd
  rw [(near_eq h e).fderiv_eq]

theorem jet_congr (h : EqOn F G D) (w : Word) : EqOn (jet F w) (jet G w) D := by
  induction w with
  | nil => exact h
  | cons i w ih => exact pd_congr ih i

theorem Smooth.congr (f : Smooth D F) (h : EqOn F G D) : Smooth D G :=
  fun z x => (f z x).congr_of_eventuallyEq (near_eq h.symm x)

end Ricci5.Kummer.AxisChart
