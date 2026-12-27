import Ricci5.KummerBootstrapNext

/-! # Interior smoothing of scalar equations and heat-coordinate changes -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bootstrap

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {P Q : Field → Prop} {n : ℕ} {i j : Ix}

variable {J : Type*} {q : Coeff J}

namespace Interior
variable (o : Interior T α D)
include o

theorem classical (a : ContDiffOn ℝ ∞ F D) (n : ℕ) : every (mixed T α D n) F := by
  intro l
  induction l generalizing F with
  | zero =>
    exact ⟨fun z m => First.c2 o.frac ((a.contDiffAt (o.openSet.mem_nhds m)).of_le
      (by simp)),a.of_le (by simp)⟩
  | succ l ih =>
    refine ⟨ih a,fun i => ih ?_⟩
    intro z m
    exact (ds_c (n:=∞) ((a.contDiffAt (o.openSet.mem_nhds m)).of_le
      (by simp)) i).contDiffWithinAt

theorem classical_low (a : ContDiffOn ℝ ∞ F D) : every (low T α D) F :=
  fun n => level_mono (P:=mixed T α D 0) (fun h => h.1) (o.classical a 0 n)

theorem smoothing (p : ∀ z ∈ D, pos q z)
    (a : ∀ i j, ContDiffOn ℝ ∞ (q.A i j) D) (f : high T α D F)
    (b : ContDiffOn ℝ ∞ G D) (h : EqOn (q.principal T F) G D) :
    ContDiffOn ℝ ∞ F D := by
  have r : every (high T α D) F := fun n =>
    (step_iff.mp (o.linear p (fun i j => o.classical_low (a i j) n)
      f (o.classical_low b n) h)).1
  have c (n : ℕ) : every (mixed T α D n) F := by
    induction n with
    | zero => exact o.init r.down
    | succ n ih => exact o.next p (fun i j => o.classical (a i j) n) r ih (o.classical b n) h
  exact contDiffOn_infty.mpr (fun n => (c n).first.2)

end Interior

end Ricci5.Bootstrap
