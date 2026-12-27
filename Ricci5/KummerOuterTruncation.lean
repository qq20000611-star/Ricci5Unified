import Ricci5.KummerOuterObserve

/-! # Liouville theorem with finitely many constraints for the last truncated scales -/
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

variable {s t : ℝ}

def testPoints (n : ℕ) (s : ℝ) : Key n s → Away (-2) :=
  (samples n s (by norm_num : (-2:ℝ) ≤ -1)).choose

theorem last_scale (r : Ancient (-1) F) (f : Power F d c M) (h : c < n+1)
    (a : Transforms inversion s F)
    (j : ∀ i, F (-2,(testPoints n s i).val) = 0)
    (u : z.1 < -1) (b : 0 < radius 0 z) : F z = 0 := by
  have q := (samples n s (by norm_num : (-2:ℝ) ≤ -1)).choose_spec _ (r.profile f h a)
  rw [← r.identity u b one_pos,← lift_value]
  refine q ?_ [] _ u.le
  intro i
  rw [lift_value]
  exact (r.identity (by norm_num) (testPoints n s i).property one_pos).trans (j i)

end Ricci5.Outer
