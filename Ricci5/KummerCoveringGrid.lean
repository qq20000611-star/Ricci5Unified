import Ricci5.KummerCoveringMeasurement

/-! # Stationary limit of the axial phase on every subcritical scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room sample decode)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order Solution)
open Parcel (Run)
open Pencil (Stroke Sheet)
open AxialFamily (fits patch)
open BaseMetric (height lateral Good)
open Outside (Above project)
open Portal (Active)
open Flux (moment spot center)
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}
    {A₀ A₁ : Site} {P : FiveManifold} {b : Tip} {d : Bool} {q : C2} {v : Spin}

open Microscope (Grid Focus)
open PeriodFrame (magnitude)

omit [FlatShape] in
theorem dilate_limit {u : ℕ → Stroke} {σ : ℕ → ℝ} {u₀ : Stroke}
    (h : Tendsto u p (𝓝 u₀)) (k : Tendsto σ p (𝓝 0)) :
    Tendsto (fun i => (u i).dilate (σ i)) p (𝓝 (Still.stop u₀.value)) := by
  have e := h.fst_nhds.prodMk_nhds ((k.smul h.snd_nhds.fst_nhds).prodMk_nhds
    (((k.pow 2).smul h.snd_nhds.snd_nhds.fst_nhds).prodMk_nhds ((k.pow 2).smul h.snd_nhds.snd_nhds.snd_nhds)))
  simp only [zero_pow (by norm_num : 2 ≠ 0),zero_smul] at e
  exact e

theorem grid_limit {H : ∀ i, Focus (B i)} {σ δ ρ₀ : ℕ → ℝ} {Y₀ : ℕ → Y}
    (g : Grid p H σ δ 1 z) (m : z ∈ slab 1)
    (j : Tendsto (fun i => (i,Y₀ i)) p (joint (p : Filter ℕ) 1 z))
    (k : Tendsto ρ₀ p (𝓝 0)) :
    ∃ o : Spin, Mark.Band o ∧ magnitude o = (1:ℝ)^2 ∧
      Tendsto (fun i => (Dial.normalized (H i) (σ i) (δ i) (Y₀ i)).dilate (ρ₀ i)) p
        (𝓝 (Still.stop o)) := by
  obtain ⟨o,a,b⟩ := Grid.select p H
  obtain ⟨u,r⟩ := Dial.track_slot g m (u:=.z) (N:=1) (.inl ⟨rfl,rfl⟩)
  obtain ⟨b₀,s⟩ := Dial.track_slot g m (u:=.zz) (N:=2) (.inr ⟨.inr rfl,rfl⟩)
  obtain ⟨d,t⟩ := Dial.track_slot g m (u:=.t) (N:=2) (.inr ⟨.inl rfl,rfl⟩)
  have h : Tracking.Track p 1 L.p.α (fun i => Dial.normalized (H i) (σ i) (δ i)) z (o,u,b₀,d) := by
    refine ((g.track b).prod (r.prod (s.prod t))).congr ?_ rfl
    filter_upwards [g.lands] with y e using (Dial.all _ _ _ _ e).symm
  exact ⟨o,Mark.allowed a,a.1.trans (one_pow 2).symm,dilate_limit (h.limit.comp j) k⟩

end Ricci5.Covering
