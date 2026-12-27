import Ricci5.KummerParcelPair
import Ricci5.KummerReductionZones

/-! # A common smallness criterion for the two spatial charts and the flat region -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Parcel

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

open Tracking
open Spatial (unit)
variable {T α : ℝ} {D : ℕ → J → Field}

namespace Run
variable (w : Run L c p) (A : ∀ i, RingAt (w.index i))

variable {D₀ : Type} [NormedAddCommGroup D₀] [NormedSpace ℝ D₀] {G : Reduction.Model D₀}
    {F : ℕ → Y → D₀} {δ θ τ : ℕ → ℝ}

def Decay (z : Y) (δ : ℕ → ℝ) : Prop :=
  w.Small A z ∧ ∀ τ : ℕ → ℝ,
    Tendsto (fun i => τ i*w.amplitude A i*δ i) p (𝓝 0) →
    Tendsto (fun i => τ i*w.amplitude A i^2) p (𝓝 0) →
    ∀ j, Decays p 1 L.p.α (fun i y => τ i * load (A i) (w.change i) y j) z

structure Rate (δ θ : ℕ → ℝ) : Prop where
  light : Tendsto (w.amplitude A) p (𝓝 0)
  thin : Tendsto δ p (𝓝 0)
  cheap : Tendsto (fun i => (w.amplitude A i)⁻¹ * θ i) p (𝓝 0)

variable {w A}
theorem Validated.decay [FiniteDimensional ℝ D₀] (h : w.Validated A z G F δ)
    (m : z ∈ Convey.Zone) (k : ∀ i, ratio (A i) = r)
    (q : w.Rate A δ θ) {d₀ : D₀} (b : Track p 1 L.p.α F z d₀) (d : Reduction.Ready G d₀)
    (e : ∀ᶠ v in joint (p : Filter ℕ) 1 z, G.price (F v.1 v.2,δ v.1) = θ v.1) :
    w.Decay A z δ := by
  have a : w.Verified A z G F δ θ :=
    ⟨⟨⟨_,d,b⟩,w.state_track A m k,q.thin,q.light,e⟩,h.checks⟩
  exact ⟨a.small_load q.cheap,fun _ l m j => h.variation a.toPacket l m j⟩

end Run

end Ricci5.Parcel
