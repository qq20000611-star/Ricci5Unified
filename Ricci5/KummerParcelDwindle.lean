import Ricci5.KummerParcelCheck

/-! # Componentwise decay of the source and cancellation of its static part -/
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

def Small (z : Y) : Prop :=
  ∀ j, Decays p 1 L.p.α (fun i y => (w.amplitude A i)⁻¹ * w.tensor A i y j) z

variable {w A}
namespace Verified
variable [FiniteDimensional ℝ D₀] (m : w.Verified A z G F δ θ)
include m

theorem small_load (d : Tendsto (fun i => (w.amplitude A i)⁻¹ * θ i) p (𝓝 0)) :
    w.Small A z := by
  intro j
  let X (k : Ix) := BaseMetric.tangent.symm (Spatial.unit k)
  have q := m.toPacket.standard m.checks.accepts (Eventually.of_forall (w.amplitude_pos A))
    d (X j.1.1) (X j.1.2)
  apply q.congr
  filter_upwards [m.checks.values] with v h
  rw [h]
  exact congrArg ((w.amplitude A v.1)⁻¹ * ·)
    (congrFun (Canvas.encode_decode (w.tensor A v.1 v.2)) j)

theorem removal (f : ℕ → Y → Fibre)
    (u : ∀ᶠ v in joint (p : Filter ℕ) 1 z,
      ∀ x y, (G.input (F v.1 v.2,δ v.1)).free Canvas.frame x y = -Canvas.decode (f v.1 v.2) x y)
    (l : Tendsto (fun i => τ i*w.amplitude A i*δ i) p (𝓝 0))
    (a : Tendsto (fun i => τ i*w.amplitude A i^2) p (𝓝 0)) (j : J) :
    Decays p 1 L.p.α (fun i y => τ i * (w.tensor A i y j - f i y j)) z := by
  let X (k : Ix) := BaseMetric.tangent.symm (Spatial.unit k)
  have q := m.toPacket.difference m.checks.accepts l a (X j.1.1) (X j.1.2)
  apply q.congr
  filter_upwards [m.checks.values,u] with v h k
  rw [h,k]
  rw [←sub_eq_add_neg]
  exact congrArg (τ v.1 * ·) (congrArg₂ (· - ·)
    (congrFun (Canvas.encode_decode (w.tensor A v.1 v.2)) j)
    (congrFun (Canvas.encode_decode (f v.1 v.2)) j))

end Verified

end Run

end Ricci5.Parcel
