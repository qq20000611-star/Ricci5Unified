import Ricci5.KummerPanelFamily

/-! # Simultaneous approach to the singular time and to zero period scale -/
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

namespace Archive
variable (w : Archive L p n)

theorem small : Tendsto (fun j => (w.index j).l) p (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  have m (j : ℕ) : (w.index j).l ≤ (w.index j).size :=
    le_add_of_nonneg_right (w.index j).positive.le
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w.approach
    (fun j => (w.index j).small.le) m,Eventually.of_forall fun j => (w.index j).small⟩

theorem last : Tendsto (fun j => (w.index j).last) p (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  have m (j : ℕ) : (w.index j).last ≤ (w.index j).size :=
    le_add_of_nonneg_left (w.index j).small.le
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w.approach
    (fun j => (w.index j).positive.le) m,Eventually.of_forall fun j => (w.index j).positive⟩

theorem time : Tendsto (fun j => (w.index j).T) p (𝓝[<] (duration s)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j => (w.index j).bound⟩
  have q := (tendsto_nhdsWithin_iff.mp w.last).1
  have a := (q.pow 2).const_sub (duration s)
  simpa only [squared,sub_sub_cancel,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] using a

theorem gate : Tendsto (fun j => Outside.width s (w.index j).l) p (𝓝 0) :=
  (width_zero s).comp w.small

theorem aperture (δ : ℝ) (h : 0 < δ) :
    ∀ᶠ j in p, ∀ t y, Mark.scale ((w.index j).path t y) < δ := by
  filter_upwards [w.small.eventually (small_family s h)] with j k
  exact k _ (w.index j).cut _ (w.index j).phase

end Archive

end Stage

end Ricci5.Panel
