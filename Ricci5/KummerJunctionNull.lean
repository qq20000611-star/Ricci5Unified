import Ricci5.KummerJunctionBolt

/-! # All observation limits are identically zero up to both time faces -/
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

theorem zero (h : Scene L c n) (w : Batch (L:=L) e p n)
    (A : ∀ i, RingAt (w.index i)) (m : z.1 ∈ Ioo (0:ℝ) 1) (d : ‖z.2‖ ≤ 2) (j : J) :
    Tendsto (fun i => (Optics.sample w.toArchive A i).field j z) p (𝓝 0) := by
  rcases Optics.alternatives p A with ⟨P,k⟩|⟨C,k⟩
  · apply (probes h w P m d j).congr'
    filter_upwards [k] with i a
    rw [Optics.sample,←a]
    rfl
  apply (cores w C m d j).congr'
  filter_upwards [k] with i a
  rw [Optics.sample,←a]
  rfl

theorem null (h : Scene L c n) (w : Batch (L:=L) e p n)
    (A : ∀ i, RingAt (w.index i)) {Q : Coeff J}
    (u : Sample.Limits p L.p.α (Optics.sample w.toArchive A) b Q) :
    Sample.Null p (Optics.sample w.toArchive A) b := by
  intro x m j
  have k := L.p.holder
  have l := ((u.bounds x m j).bound k).lower.value
  have a : ‖x.2‖ < 2 := lt_of_le_of_lt (by simpa using m.2 : ‖x.2‖ ≤ 1) (by norm_num)
  have y : ∀ᶠ z : Y in 𝓝 x, ‖z.2‖ < 2 :=
    continuousAt_snd.norm.eventually (gt_mem_nhds a)
  filter_upwards [l.around,self_mem_nhdsWithin,y.filter_mono nhdsWithin_le_nhds] with z r f q
  let D := Ioo (0:ℝ) 1 ×ˢ (univ : Set E)
  have v : z ∈ closure D := by
    unfold D
    rw [closure_prod_eq,closure_Ioo zero_ne_one,closure_univ]
    exact ⟨f,mem_univ _⟩
  have : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp v
  have d : D ⊆ slab 1 := fun _ i => Ioo_subset_Icc_self i.1
  have c := ((r.drop k.pos k.lt.le).local_limit.cont k).mono d
  refine tendsto_nhds_unique c.tendsto (tendsto_const_nhds.congr' ?_)
  have t : ∀ᶠ y : Y in 𝓝 z, ‖y.2‖ < 2 :=
    continuousAt_snd.norm.eventually (gt_mem_nhds q)
  filter_upwards [self_mem_nhdsWithin,t.filter_mono nhdsWithin_le_nhds] with v a b
  exact (zero h w A a.1 b.le j).limUnder_eq.symm

end Ricci5.Junction
