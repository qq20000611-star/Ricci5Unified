import Ricci5.KummerParcelNormalized
import Ricci5.KummerReductionDecay

/-! # Verifying the normalized pencil on an arbitrary converging family of readers -/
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

def Checks (z : Y) (G : Reduction.Model D₀) (F : ℕ → Y → D₀) (δ : ℕ → ℝ) : Prop :=
  ∀ᶠ v in joint (p : Filter ℕ) 1 z,
    Portal.Test (G.input (F v.1 v.2,δ v.1))
      ((Canvas.sample (raw (A v.1) (w.state v.1)) ((path (A v.1)).act v.2)).dilate
        (length (A v.1))) (w.tensor A v.1 v.2)

structure Verified (z : Y) (G : Reduction.Model D₀) (F : ℕ → Y → D₀) (δ θ : ℕ → ℝ)
    : Prop extends Reduction.Packet p 1 L.p.α z G F (w.wave A) δ (w.amplitude A) θ where
  checks : w.Checks A z G F δ

variable {w A}
namespace Checks
omit [NormedAddCommGroup D₀] [NormedSpace ℝ D₀]
variable (m : w.Checks A z G F δ)
include m

theorem accepts : Reduction.Accepts p 1 z G F (w.wave A) δ (w.amplitude A) := by
  filter_upwards [m] with v h
  unfold wave amplitude profile
  rw [smul_inv_smul₀ (Parcel.positive _ _).ne']
  exact h.valid

theorem values : ∀ᶠ v in joint (p : Filter ℕ) 1 z,
    Reduction.source G F (w.wave A) δ (w.amplitude A) v.1 v.2 =
      Canvas.decode (w.tensor A v.1 v.2) := by
  filter_upwards [m] with v h
  unfold Reduction.source wave amplitude profile
  rw [smul_inv_smul₀ (Parcel.positive _ _).ne']
  exact h.eqn

end Checks

end Run

end Ricci5.Parcel
