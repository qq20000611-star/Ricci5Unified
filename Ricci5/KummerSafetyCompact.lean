import Ricci5.KummerSafetyModel

/-! # Limit of the reference metric at a varying time in the normalized slab -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Safety

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration ρ component project)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open BaseMetric (Definite)
open Microscope (Focus)
variable {L : Setup} [FlatShape] {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {P : FiveManifold} {A : Site}
    {I : Type*} {d : Filter I} {p : Ultrafilter ℕ}
variable {B : ℕ → Stage L} {Q : ∀ i, Probe (B i)} {R : ∀ i, Core (B i)}
    {v : ℕ → Tensor}
variable (e : (L.p.m : ℝ)+1/2 ≤ c+1) (k : 0 ≤ c)
    (m : Tendsto (fun i => (B i).l) p (𝓝[>] 0))
    (h : ∀ i, Convey.Expanded c (B i) (v i) (budget (B i).l))

open Reading (center)
omit [FlatShape] in
theorem mark (p : Ultrafilter ℕ) (u : ℕ → ℝ) (h : ∀ i, u i ∈ Icc 0 1) :
    ∃ t, Tendsto (fun i => (i,u i,(0:E))) p (joint p 1 (t,0)) := by
  obtain ⟨t,_,k⟩ := ultra_compact (p:=p) isCompact_Icc (Eventually.of_forall h)
  refine ⟨t,tendsto_id.prodMk (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)⟩
  · exact k.prodMk_nhds tendsto_const_nhds
  exact Eventually.of_forall h

include m
theorem cap_limit (R : ∀ i, Core (B i)) :
    ∃ f, Pencil.Positive f ∧ Tendsto (fun i => build (capBase (R i))) p (𝓝 f) := by
  obtain ⟨t,k⟩ := mark p (fun i => center (B i).T (R i).radius (R i).t)
    (fun i => Weighted.sub _ (R i).admits.mark)
  obtain ⟨o,b,w⟩ := CapLens.Core.extract p m R
  have g := ((w.state (t,0)).limit.comp k).fst_nhds.fst_nhds
  refine ⟨_,?_,g.congr' (Eventually.of_forall fun i => cap_metric (R i))⟩
  change Pencil.Positive (CapLens.Core.fixed L o b (t,0)).1.val
  rw [CapLens.Core.fixed,base,positive_iff]
  exact BaseMetric.definite_iff.mpr (CapLens.definite w.band _ _ _)

theorem far_limit (Q : ∀ i, Probe (B i)) :
    ∃ f, Pencil.Positive f ∧ Tendsto (fun i => build (farBase (Q i))) p (𝓝 f) := by
  obtain ⟨t,k⟩ := mark p (fun i => center (B i).T (Q i).radius (Q i).t)
    (fun i => Weighted.sub _ (Q i).valid.admits.mark)
  have b : ‖((t,0):Y).2‖ < 2 := by simp
  rcases Reading.Probe.alternatives p Q m with w | ⟨o,η,τ,y,q,d⟩
  · have g := ((w.state_limit b).limit.comp k).fst_nhds.fst_nhds
    refine ⟨_,?_,g.congr' (Eventually.of_forall fun i => far_metric (Q i))⟩
    exact positive_iff.mpr (BaseMetric.definite_iff.mpr Horizon.definite)
  have g := ((d.state_limit b).limit.comp k).fst_nhds.fst_nhds
  refine ⟨_,?_,g.congr' (Eventually.of_forall fun i => far_metric (Q i))⟩
  change Pencil.Positive (Twisted.fixed ((o,η),τ,y) (t,0)).1.val
  rw [Twisted.fixed,base,positive_iff]
  exact BaseMetric.definite_iff.mpr (Twisted.definite d.h.band (d.regular b) η τ)

end Ricci5.Safety
