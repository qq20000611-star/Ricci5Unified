import Ricci5.KummerPanelDirections

/-! # Convergence of the physical operator and the local heat deficit -/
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

variable {z : Y}

def frozen (z : Y) (j : ℕ) :=
  Horizon.state AxialFamily.fits ((w.index j).path z.1 (project z.2).2) z

theorem opening (t : ℝ) (y : Circle) :
    Tendsto (fun j => Mark.scale ((w.index j).path t y)) p (𝓝 0) := by
  apply tendsto_order.mpr
  exact ⟨fun a h => Eventually.of_forall fun j =>
    h.trans ((w.index j).valid.ready.band t y).scale_pos,
    fun a h => (w.aperture a h).mono fun _ d => d t y⟩

theorem flat (k : 0 < Outside.ρ z.2) : Tendsto (w.frozen z) p (𝓝 Horizon.frozen) :=
  Horizon.collapse AxialFamily.fits k (fun j => (w.index j).valid.ready.band _ _)
    (fun j => (w.index j).directions_of _ _) (w.opening _ _) z.1

theorem interior (m : t ∈ Ioo 0 (duration s)) :
    ∀ᶠ i in p, t ∈ Ioo 0 (w.index i).T := by
  filter_upwards [(tendsto_nhdsWithin_iff.mp w.time).1.eventually (lt_mem_nhds m.2)] with i e
  exact ⟨m.1,e⟩

theorem difference (m : z ∈ Puncture.exterior Outer.physical (duration s))
    (e : ∀ j, Puncture.Bound p s.p.α (w.exterior j) z) (j : J) :
    Tendsto (fun i => Puncture.deficit (w.exterior j i) z -
      (w.index i).law (w.U i) z.1 z.2 j) p (𝓝 0) := by
  have d := Horizon.difference (W:=fun i => component (w.U i)) (z:=z) (w.flat m.2)
    (fun j => Puncture.Bound.converges s.p.holder (e j)) j
  apply d.congr'
  filter_upwards [w.interior m.1] with i a
  exact congrArg (_-·) (Horizon.eval_eq (layer ((w.index i).localMetric z.1 z.2))
    (raise ((w.index i).localMetric z.1 z.2)) (z:=z) a
    (Outside.smooth (w.reply i).regular m.2 (Ioo_subset_Icc_self a)) j)

end Series

end Stage

end Ricci5.Panel
