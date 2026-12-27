import Ricci5.KummerJunctionNull
import Ricci5.KummerEchoLimits
import Ricci5.KummerReadingDetection

/-! # Rigidity for the actual joint family of core and exterior gauges -/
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

open Weighted

theorem tracks (d : Scene L c n) (v : Stage.Seq (CapLens.scope (L:=L) e) p n)
    (x : ℕ → CapLens.Index L) (b : Bool)
    (h : ∀ᶠ i in p, (Test.track v.tests x i).initial = b) :
    (∃ Q, Sample.Limits p L.p.α (Test.track v.tests x) b Q) ∧
    Sample.Null p (Test.track v.tests x) b := by
  let w := Stage.Seq.series v
  let A := fun i => CapLens.choose (w.index i) (x i)
  have u : Test.track v.tests x = Optics.sample w.toArchive A := rfl
  rw [u] at h ⊢
  obtain ⟨Q,g⟩ := Echo.sample_limit w d A h
  exact ⟨⟨Q,g⟩,null d w A g⟩

theorem rigidity (e : 0 ≤ c+1) (d : Scene L c n) :
    (Problem.family (Stage.family (CapLens.scope (L:=L) e) n)).Rigidity := by
  intro p _ v
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mp
    (Reading.cost_limit (Stage.Seq.series v) (CapLens.covers e) d),
    tracks d v⟩

end Ricci5.Junction
