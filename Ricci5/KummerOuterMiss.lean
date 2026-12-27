import Ricci5.KummerOuterWeight

/-! # Families of lines avoiding a prescribed puncture -/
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

def keep (v : N) (j : Fin 4) (y : Y) : Prop := y.2 j.succ ≠ v j

theorem kept (v : N) (j : Fin 4) : ∀ᵐ y : Y, keep v j y := by
  have a : ∀ᵐ x : Ix → ℝ, x j.succ ≠ v j := by
    rw [ae_iff,volume_pi]
    simpa only [not_not] using Measure.pi_hyperplane (fun _ : Ix => (volume : Measure ℝ))
      j.succ (v j)
  exact Measure.quasiMeasurePreserving_snd.ae
    ((PiLp.volume_preserving_ofLp Ix).quasiMeasurePreserving.ae a)

theorem keep_pos {j : Fin 4} (h : keep v j y) : 0 < radius v y := by
  apply norm_sub_pos_iff.mpr
  exact fun e => h (congrArg (fun x : N => x j) e)

theorem regular_ae (v : N) : ∀ᵐ y : Y, 0 < radius v y := (kept v 0).mono fun _ h => keep_pos h

theorem spare (i : Dir) : ∃ j : Fin 4, (dir i).2 j.succ = 0 := by
  cases i with
  | none => exact ⟨0,rfl⟩
  | some i =>
    by_cases h : (0 : Fin 4).succ = i
    · subst i; exact ⟨1,by simp [dir,e]⟩
    exact ⟨0,by simp [dir,e]; exact h⟩

theorem invariant {j : Fin 4} (h : (dir i).2 j.succ = 0) (v : N) (x : Y) (t : ℝ) :
    keep v j (x + t • dir i) ↔ keep v j x := by
  simp [keep,h]

def keepF (v : N) (j : Fin 4) (F : Field) : Field := {y | keep v j y}.indicator F

theorem keep_ae (v : N) (j : Fin 4) (F : Field) : keepF v j F =ᵐ[volume] F :=
  (kept v j).mono fun _ h => indicator_of_mem h _

theorem keep_deriv {j : Fin 4} (e : (dir i).2 j.succ = 0)
    (h : 0 < radius v y → HasLineDerivAt ℝ F (G y) y (dir i)) :
    HasLineDerivAt ℝ (keepF v j F) (keepF v j G y) y (dir i) := by
  have p (t : ℝ) := invariant e v y t
  unfold HasLineDerivAt keepF
  by_cases b : keep v j y
  · simp only [fun t => indicator_of_mem (s:={x | keep v j x}) ((p t).mpr b) F,
      indicator_of_mem (s:={x | keep v j x}) b G]
    exact h (keep_pos b)
  simp only [fun t => indicator_of_notMem (s:={x | keep v j x}) (mt (p t).mp b) F,
    indicator_of_notMem (s:={x | keep v j x}) b G]
  exact hasDerivAt_const _ _

end Ricci5.Outer
