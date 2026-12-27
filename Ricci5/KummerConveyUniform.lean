import Ricci5.KummerConveyExpanded

/-! # A uniform change of phase and terminal time for a controlled linear response -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Convey

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens Rescaling
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.Terminal Terminal.Mirror Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {B : ℕ → Stage L} {a : Stage L} {i : ℕ}
    {σ δ θ g : ℕ → ℝ} {X : ℕ → E} {z : Y} {t r : ℝ} {j : J} {U : Tensor}

def Small (L : Setup) (n : ℕ) (e : 0 ≤ c+1) (d : ℝ) :=
  ∀ a : Stage L, a.size ≤ d → ∀ M, 0 ≤ M → M ≤ d →
    ∀ F (v : Outside.Modes n) U, a.Reply F v U → (CapLens.scope e a).data F M →
      ‖v‖ ≤ 1 → (CapLens.scope e a).bound U 1 →
      ∀ b : Stage L, b.l = a.l → b.T ≤ a.T → Expanded c b U d⁻¹

theorem uniform (L : Setup) (n : ℕ) (e : 0 ≤ c+1) : ∃ d > 0, Small L n e d := by
  classical
  by_contra! h
  let r (i : ℕ) := 1/((i:ℝ)+1)
  have bad (i : ℕ) : ¬ Small L n e (r i) := h _ (by unfold r; positivity)
  unfold Small at bad
  push Not at bad
  choose A z M j q F v U k u b a B m l t using bad
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have y : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have g : Tendsto r p (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left y
  have x : Tendsto (fun i => (A i).size) p (𝓝 0) :=
    squeeze_zero (fun i => (add_pos (A i).small (A i).positive).le) z g
  let w : Batch (L:=L) e p n := ⟨⟨A,U,F,v,M,x,squeeze_zero j q g,j,fun i => (k i).regular,
    fun i => (u i).2,b,a⟩,fun i => (u i).1,k⟩
  have d : Pair w B := ⟨m,l⟩
  have g' : Tendsto r p (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨g,Eventually.of_forall fun i => (show 0 < r i by unfold r; positivity)⟩
  have f : Tendsto (fun i => (r i)⁻¹) p atTop := g'.inv_tendsto_nhdsGT_zero
  obtain ⟨i,o⟩ := (d.expanded f).exists
  exact t i o

end Ricci5.Convey
