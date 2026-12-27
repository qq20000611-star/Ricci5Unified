import Ricci5.KummerPanelExterior

/-! # Agreement with the prescribed terminal moment control on the punctured cover -/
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

variable {z : Y} {c : ℝ}

def Scene (s : Setup) (c : ℝ) (n : ℕ) :=
  Puncture.Tuning Outer.physical Outer.angles s.z (duration s)
    (duration s/4) (duration s/2) c n

theorem scene (s : Setup) (h : (n:ℝ) < c) (u : c < n+1) : Scene s c n :=
  ⟨Outer.aligned,(Outer.cell_periods Outer.aligned).subset,
    ⟨by linarith [duration_pos s],by linarith [duration_pos s],by linarith [duration_pos s]⟩,s.hz,h,u⟩

theorem open_time (m : t ∈ Ico 0 (duration s)) :
    ∀ᶠ i in p, t ∈ Icc 0 (w.index i).T := by
  filter_upwards [(tendsto_nhdsWithin_iff.mp w.time).1.eventually (lt_mem_nhds m.2)] with i e
  exact ⟨m.1,le_of_lt e⟩

theorem limit_law (h : z ∈ Puncture.exterior Outer.physical (duration s)) (j : J)
    (q : Scene s c n) :
    ∀ᶠ i in p, (w.index i).law (w.U i) z.1 z.2 j = component (w.F i) j z +
      Puncture.input q (parity_sq (odd j)) (w.coeff i j) z := by
  have d : 0 < Outside.ρ z.2 := h.2
  filter_upwards [w.open_time ⟨h.1.1.le,h.1.2⟩,w.aperture (Outside.ρ z.2/6) (by positivity),
    w.gate.eventually (gt_mem_nhds (half_pos d))] with i m a b
  rw [(w.reply i).silent m (by linarith [a z.1 (project z.2).2]) j,
    gate_outer (width_pos s (w.index i).small) (by linarith),one_mul]
  rfl

theorem cost_le (j : J) (i : ℕ) : ‖w.coeff i j‖ ≤ 1 :=
  (norm_le_pi_norm (w.coeff i) j).trans (w.cost i)

end Series

end Stage

end Ricci5.Panel
