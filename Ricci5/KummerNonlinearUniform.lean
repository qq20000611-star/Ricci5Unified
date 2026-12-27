import Ricci5.KummerDepotBound
import Ricci5.KummerOffsetForce

/-! # Uniform estimates for the actual nonlinear map before the fixed point -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Nonlinear

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
open Kummer.Terminal Terminal.Mirror
open Microscope (Focus)
open Cascade (Universe force phase state)
open Outside (duration)
open AxialFamily (fits)
variable {e : 0 ≤ c+1} {δ : ℝ} {x₀ : Point}

def rhs (a : Stage L) (U : Tensor) (j₀ : Fin 3) (v : Point) :=
  Cascade.correction L a.l a.H U (Offset.delta L a.l a.H U) 0
    (v.1-L.b) (Circle.exp v.2) j₀

def Caps (c : ℝ) (a : Stage L) (U : Tensor) (F : Focus a) : Prop :=
  ∀ j₀, Terminal.Source (cyl L.slab F.pin F.mass) (rhs a U j₀) L.p.α 0 F.mass
    (Depot.constant L c * L.localSize a.l F.pin F.mass)

def OnStage (L : Setup) (e : 0 ≤ c+1) (δ s : ℝ) : Prop :=
  ∀ a : Stage L, a.size ≤ s → ∀ U ∈ Pond.states L c a.l (Safety.budget a.l),
    (CapLens.scope e a).data (Meter.cut a (Rhythm.source L a.l a.H U))
      (Safety.budget a.l * δ) ∧ ∀ F : Focus a, Caps c a U F

theorem stages (e : 0 ≤ c+1) (k : L.p.m = 1000) (u : 2701 ≤ c) (d : c+1 ≤ 2996)
    (v : 0 < δ) : ∃ s > 0, OnStage L e δ s := by
  have g : ∀ᶠ s in 𝓝[>] 0, OnStage L e δ s := by
    apply Safety.eventually_small
    intro p t l b
    unfold OnStage at b
    push Not at b
    choose A h W w f using b
    have y : Tendsto (fun i => (A i).size) p (𝓝 0) := squeeze_zero
      (fun i => (add_pos (A i).small (A i).positive).le) h (tendsto_nhds_of_tendsto_nhdsWithin l)
    let R : Parcel.Run L c p := ⟨by linarith,by rw [k]; norm_num; linarith,A,W,y,w⟩
    have : ∀ i, Nonempty (Focus (A i)) :=
      fun i => ⟨⟨0,0,⟨le_rfl,(A i).cut.pos.le⟩⟩⟩
    have cap : ∀ᶠ i in p, ∀ F : Focus (A i), Caps c (A i) (W i) F := by
      apply ultra_all
      intro H
      exact Depot.uniform R H k u d
    obtain ⟨i,q,r⟩ := ((Meter.controlled R k d v).and cap).exists
    obtain ⟨F,j₀⟩ := f i q
    exact j₀ (r F)
  exact (g.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists.imp fun _ h => ⟨h.2,h.1⟩

end Ricci5.Nonlinear
