import Ricci5.KummerParcelSubtract

/-! # Applying the same local identity at the state and at the origin -/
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

def idle : Run L c p :=
  { w with
    state := 0
    mem := fun i => Offset.zero L c _ (w.pos i).le }

def change (i : ℕ) :=
  Offset.delta L (w.index i).l (w.index i).H (w.state i)

def Validated (z : Y) (G : Reduction.Model D₀) (F : ℕ → Y → D₀) (δ : ℕ → ℝ) : Prop :=
  ∀ᶠ v in joint (p : Filter ℕ) 1 z, ∀ U N, Portal.Active (w.index v.1) U N →
    Portal.Test (G.input (F v.1 v.2,δ v.1))
      ((Canvas.sample (raw (A v.1) U) ((path (A v.1)).act v.2)).dilate
        (length (A v.1))) (load (A v.1) N v.2)

variable {w A}
namespace Validated
variable (h : w.Validated A z G F δ)
include h

omit [NormedAddCommGroup D₀] [NormedSpace ℝ D₀] in
theorem checks : w.Checks A z G F δ := by
  filter_upwards [h,joint_fst.eventually w.active] with v u d using u _ _ d

omit [NormedAddCommGroup D₀] [NormedSpace ℝ D₀] in
theorem base : ∀ᶠ v in joint (p : Filter ℕ) 1 z,
    ∀ x y, (G.input (F v.1 v.2,δ v.1)).free Canvas.frame x y =
      -Canvas.decode (w.idle.tensor A v.1 v.2) x y := by
  filter_upwards [h,joint_fst.eventually w.idle.active] with v u d x y
  have b := u 0 _ d
  rw [flat_sample] at b
  rw [show w.idle.tensor A v.1 v.2 = load (A v.1) (w.idle.force v.1) v.2 from rfl,←b.eqn]
  have k := (G.input (F v.1 v.2,δ v.1)).normalized Canvas.frame 0 x y 0
    (by rw [zero_smul]; exact b.valid)
  apply neg_eq_iff_eq_neg.mp
  simpa using k.symm

theorem variation [FiniteDimensional ℝ D₀]
    (q : Reduction.Packet p 1 L.p.α z G F (w.wave A) δ (w.amplitude A) θ)
    (l : Tendsto (fun i => τ i*w.amplitude A i*δ i) p (𝓝 0))
    (a : Tendsto (fun i => τ i*w.amplitude A i^2) p (𝓝 0)) (j : J) :
    Decays p 1 L.p.α (fun i y => τ i * load (A i) (w.change i) y j) z := by
  have e : w.Verified A z G F δ θ := ⟨q,h.checks⟩
  apply (e.removal _ h.base l a j).congr
  filter_upwards with v
  rw [change,Offset.delta,load_sub]
  rfl

end Validated

end Run

end Ricci5.Parcel
