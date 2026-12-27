import Ricci5.KummerA3DefectUniform

/-! # Constructing a common geometric error budget by dominated convergence -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
variable {I : ℕ → Type*} {σ K : ℝ}
namespace ShellDefect
variable (e : ShellDefect I σ K)

def budget (n : ℕ) := ∑' j, e.envelopeAt n j

theorem budget_nn (n : ℕ) : 0 ≤ e.budget n := tsum_nonneg (e.envelope_nn n)

include e in
theorem series_major : Summable (fun j : ℕ => K * ratio (σ+2)^j) :=
  (summable_geometric_of_lt_one (ratio_pos _).le
    (ratio_lt_one (by linarith [e.positive]))).mul_left K

theorem summable (n : ℕ) : Summable (e.envelopeAt n) :=
  e.series_major.of_nonneg_of_le (e.envelope_nn _) (e.envelope_major n)

theorem limit : Tendsto e.budget atTop (𝓝 0) := by
  have t := tendsto_tsum_of_dominated_convergence (f:=e.envelopeAt) (g:=fun _ => 0)
    e.series_major e.fixed (.of_forall fun n j =>
      by rw [Real.norm_of_nonneg (e.envelope_nn n j)]; exact e.envelope_major n j)
  simpa only [tsum_zero] using! t

theorem total (n : ℕ) (i : I n) :
    ∃ D, HasSum (fun j => ((e.box n i).radius j)^4 * (e.box n i).decay σ j * e.d n i j) D ∧
      D ≤ e.budget n / (e.box n i).a^2 := by
  have f : Summable (e.mass n i) :=
    (e.summable n).of_nonneg_of_le (e.nn n i) (e.envelope_dominates n i)
  have l := f.tsum_le_tsum (e.envelope_dominates n i) (e.summable n)
  have u := (e.box n i).pos
  refine ⟨(∑' j, e.mass n i j) / (e.box n i).a^2,?_,
    div_le_div_of_nonneg_right l (sq_nonneg _)⟩
  convert f.hasSum.div_const ((e.box n i).a^2) using 1
  funext j
  dsimp only [mass]
  field_simp

def defect (n : ℕ) (i : I n) : Defect (e.box n i) σ (e.budget n) where
  d := e.d n i
  nn := e.nonneg n i
  D := (e.total n i).choose
  sum := (e.total n i).choose_spec.1
  bound := (e.total n i).choose_spec.2

end ShellDefect

end Ricci5.Kummer.MovingCap
