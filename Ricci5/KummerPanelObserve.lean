import Ricci5.KummerPanelLimits

/-! # Passing the physical terminal measurements to the last-scale exclusion -/
set_option maxHeartbeats 380000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Panel

open Kummer Kummer.AxisHeat Kummer.Main
open ProductAtlas AtlasHeat Parametrix
open AxialFamily Outside
variable [FlatShape] {s : Setup} {l t r T M : ℝ} {H : Setup.Triple}
  {U F : Tensor} {n : ℕ} {f : BaseMetric.Path}

open SliceHeat

namespace Stage
variable {i : Stage s} {v : Modes n} {D : Tensor}

open Weighted Cylinder
variable {K : Type} {a : Scope i K}

variable {L : ∀ i : Stage s, Scope i K} {p : Ultrafilter ℕ}

namespace Series
variable (w : Series L p n)

def exterior (j : J) (i : ℕ) := component (w.U i) j

def final (j : J) (d : ℕ → ℝ) (i : ℕ) :=
  zoom (w.U i) j s.z (duration s) (w.index i).last (d i)

theorem flip (j : J) (d : ℕ → ℝ) :
    Puncture.Model.Flip p (w.final j d) (parity j) :=
  fun z _ => Eventually.of_forall fun _ => Outside.flip _ _ _ _ _ _ z

theorem correct (j : J) (d : ℕ → ℝ) :
    Puncture.Model.Correct p (w.final j d) n (parity j) := by
  intro x
  refine ⟨fun _ => (-2,(Outer.testPoints n (parity j) x).val),tendsto_const_nhds,
    tendsto_const_nhds.congr' ?_⟩
  exact Eventually.of_forall fun i => ((w.reply i).tests j (d i) x).symm

theorem excluded (j : J) (d : ℕ → ℝ) {c b : ℝ} (h : c < n+1)
    (q : Puncture.Model p s.p.α (-1) b c M (w.final j d)) :
    Puncture.Excluded p s.p.α (-1) (w.final j d) :=
  .last rfl q h (w.flip j d) (w.correct j d)

theorem periodic (j : J) (i : ℕ) {v : E} (m : v ∈ Outer.physical.Λ) (z : Y) :
    w.exterior j i (z.1,z.2+v) = w.exterior j i z :=
  component_periodic (w.reply i).symmetric m j z

theorem zero (j : J) (i : ℕ) (x : E) : w.exterior j i (0,x) = 0 := by
  change (if 0 < Outside.ρ x then frame x (w.U i (0,project x)) j else 0) = _
  rw [(w.reply i).zero,map_zero]
  simp

end Series

end Stage

end Ricci5.Panel
