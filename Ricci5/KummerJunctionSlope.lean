import Ricci5.KummerJunctionSample

/-! # Continuous exterior readout on a nonsingular choice of slope -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Junction

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open Lens (zoom inspect inspectAll)
open Voyage (Path rad size Vanish)
open Heart (scale gain)
open Kummer.EHBolt Kummer.Forms
variable {z : Y} {x : E} {t r s T M u v : ℝ} {j : J}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L} {σ g : ℕ → ℝ} {X : ℕ → E}
    {q : C2} {b : Bool} {i₀ : Tip} {d₀ : Bool} {f : ∀ i, Focus (w.index i)} {Q : ℕ → C2}

omit [FlatShape] in
theorem side (m : 0 < flatNorm q) : ∃ d : Bool, lead d q ≠ 0 := by
  by_cases l : q.1 = 0
  · refine ⟨true,?_⟩
    change q.2 ≠ 0
    intro a
    simp [flatNorm,l,a] at m
  exact ⟨false,l⟩

def jac (d : Bool) (q : C2) := Reframe.lift (fderiv ℝ (encodeFlat d) q)

theorem jac_cont (h : lead d₀ q ≠ 0) : ContinuousAt (jac d₀) q :=
  Reframe.smooth.continuous.continuousAt.comp
    ((Reframe.encode_smooth h).fderiv_right (by simp : 0+1 ≤ (∞:WithTop ℕ∞))).continuousAt

omit [FlatShape] in
theorem eventually_ok (h : lead d₀ q ≠ 0) (l : Tendsto Q p (𝓝 q)) :
    ∀ᶠ i in p, lead d₀ (Q i) ≠ 0 := by
  have a : Continuous (lead d₀) := by cases d₀; exact continuous_fst; exact continuous_snd
  exact (a.continuousAt.tendsto.comp l).eventually (eventually_ne_nhds h)

end Ricci5.Junction
