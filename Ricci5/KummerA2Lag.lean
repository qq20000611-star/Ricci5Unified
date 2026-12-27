import Ricci5.KummerA2Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Smooth cutoffs separated from zero lag -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def window := Icc (1/4:ℝ) 4

structure Lag (a : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  outside : ∀ t, t ∉ window → a t = 0

namespace Lag
variable {a : ℝ → ℝ} (h : Lag a)
include h

theorem off {t : ℝ} (p : t ∉ window) : a =ᶠ[𝓝 t] fun _ => 0 :=
  (isClosed_Icc.isOpen_compl.eventually_mem p).mono fun y m => h.outside y m

theorem derivative : Lag (deriv a) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.smooth).2,?_⟩
  intro t p
  rw [(h.off p).deriv_eq,deriv_const']

theorem mul {b : ℝ → ℝ} (s : ∀ t, 0 < t → ContDiffAt ℝ ∞ b t) :
    Lag (fun t => a t * b t) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun t => ?_,fun t p => by rw [h.outside _ p,zero_mul]⟩
  by_cases p : t ∈ window
  · exact h.smooth.contDiffAt.mul (s t (lt_of_lt_of_le (by norm_num : 0 < (1/4:ℝ)) p.1))
  exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    ((h.off p).mono fun _ b => by simp [b])

theorem bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ t, |a t| ≤ M := by
  have c : HasCompactSupport a :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (K:=window) fun x m => Classical.byContradiction fun e => m (h.outside x e)
  obtain ⟨M,b⟩ := c.exists_bound_of_continuous h.smooth.continuous
  exact ⟨max 1 M,le_max_left _ _,fun t => (b t).trans (le_max_right _ _)⟩
end Lag

end Ricci5.Kummer.AxisHeat
