import Ricci5.KummerSpanGaugeRead

/-! # Compactness rules out growth along any choice of observation sites -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.SpanGauge

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}
open Rescaling (Anchor Profile mass clock Estimate centerAt)
open CapScale (dilate)
open Heart (scale)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}
variable {Q : ℕ → C2}

namespace Family
variable (k : Family w f R Q)
include k

theorem controlled (i₀ : Tip) (d₀ : Bool) (j : J) :
    ∃ M, ∀ᶠ i in p, amount c (w.U i) (f i) (R i) (Q i) i₀ d₀ j ≤ M := by
  obtain ⟨t,d,m⟩ := k.center
  have a := (k.jets d i₀ d₀ j).converges L.p.holder one_pos d
  have l : Tendsto (fun i => (i,mark f R i)) p (joint p 1 (t,0)) :=
    tendsto_id.prodMk (tendsto_nhdsWithin_iff.mpr ⟨m,k.placed⟩)
  let F := fun i => sampleField c (w.U i) (f i) (R i) (Q i) i₀ d₀ j
  have b : Tendsto (fun i => total (F i) (mark f R i)) p (𝓝 (total (limit p F) (t,0))) :=
    (((Filter.Tendsto.comp a.value l).abs.add (Filter.Tendsto.comp a.clock l).abs).add
      (Filter.Tendsto.comp (a.second 0 0) l).abs)
  exact ⟨_,b.eventually (ge_mem_nhds (lt_add_one _))⟩

end Family

end Ricci5.SpanGauge
