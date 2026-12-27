import Ricci5.KummerFluxMeasurement

/-! # Transferring decay of the model observable to the physical measurement -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order)
open Parcel (Run amp)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}
open Tracking
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {N : Reduction.Model D} {e : D} {F : ℕ → Y → D} {δ θ : ℕ → ℝ}

variable {C : ℕ → ℝ}

def Recorded (w : Run L order p) (A : ∀ i, RingAt (w.index i)) (C : ℕ → ℝ) :=
  ∀ᶠ i in p, Measured (A i) (w.state i) (C i)

def Decays (p : Ultrafilter ℕ) (A : ∀ i, RingAt (B i)) (C : ℕ → ℝ) :=
  Tendsto (fun i => Parcel.length (A i) * C i) p (𝓝 0)

theorem transfer [FiniteDimensional ℝ D] (m : L.p.m = 1000) (w : Run L order p)
    (A : ∀ i, RingAt (w.index i)) (d : z ∈ Convey.Zone) (o : Sees p A z)
    (k : ∀ i, Parcel.ratio (A i) = r) (j : w.Rate A δ θ)
    (b : Track p 1 L.p.α F z e) (n : Prepared N e) (q : ∀ i y, N.price (F i y,δ i) = θ i)
    (c : Recorded w A C)
    (h : ∀ᶠ v in joint p 1 z, Portal.Active (w.index v.1) (w.state v.1) (w.force v.1) →
      AtPoint (A v.1) v.2 (w.state v.1) (C v.1) →
      Corresponds (A v.1) v.2 N (F v.1 v.2) (δ v.1) (w.state v.1) (C v.1)) :
    Decays p A C := by
  apply (test m w A d o k j b n q).congr'
  unfold Sees at o
  filter_upwards [o.eventually h,w.active,c] with i e₁ h₁ j₁
  exact (e₁ h₁ j₁.here).value

omit [FlatShape] in
theorem price (m : L.p.m = 1000) : 2*2+(order+1) ≤ (L.p.m:ℝ)*3 := by
  rw [m]
  norm_num [order]

end Ricci5.Flux

