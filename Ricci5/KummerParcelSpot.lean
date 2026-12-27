import Ricci5.KummerParcelMagnification

/-! # Physical sampling at a probe or at a point over the exceptional divisor -/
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

open Lens
def origin : RingAt a → E := Sum.elim Probe.x Core.origin
def shift : RingAt a → ℝ := Sum.elim Probe.shift Core.shift
def length : RingAt a → ℝ := Sum.elim Probe.radius Core.mass
def gain (c : ℝ) : RingAt a → ℝ := Sum.elim (fun P => P.gain c) (fun Q => Q.gain c)
def raw : RingAt a → Tensor → J → Field :=
  Sum.elim (fun _ => component) (fun Q => CapLens.carry Q.mass Q.b Q.d)
def ratio : RingAt a → ℝ := Sum.elim (fun _ => 1) (fun _ => (Reading.shrink L)⁻¹)
def path (q : RingAt a) := zoom (shift q) (Optics.radius q) (origin q)
def amp (c : ℝ) (q : RingAt a) := Safety.budget a.l / gain c q
def profile (c : ℝ) (q : RingAt a) (U : Tensor) (y : Y) :=
  (amp c q)⁻¹ • (Canvas.sample (raw q U) ((path q).act y)).dilate (length q)
def load (q : RingAt a) (F : Tensor) (y : Y) := length q ^ 2 • live (raw q F) ((path q).act y)

theorem view (q : RingAt a) (c : ℝ) (U : Tensor) :
    (Optics.chart c q).view U =
      inspectAll (gain c q) (shift q) (Optics.radius q) (origin q) (raw q U) := by
  cases q <;> rfl

theorem pos (q : RingAt a) (c : ℝ) : 0 < gain c q := by
  cases q with
  | inl P => exact inv_pos.mpr (P.valid.positive c)
  | inr Q => exact Q.gain_pos c

theorem positive (q : RingAt a) (c : ℝ) : 0 < amp c q :=
  div_pos (Safety.pos a.small) (pos q c)

theorem scaled (q : RingAt a) : Optics.radius q * ratio q = length q := by
  cases q with
  | inl P => exact mul_one _
  | inr Q =>
    change Reading.shrink L * Q.mass * (Reading.shrink L)⁻¹ = Q.mass
    have := Reading.shrink_pos L
    field_simp

theorem smooth (q : RingAt a) (h : RegularField a.T L.p.α U) (j : z ∈ slab 1)
    (m : ‖z.2‖ ≤ 2) : ∀ k, Smooth a.T (raw q U k) ((path q).act z) := by
  cases q with
  | inl P => exact Outside.smooth h (P.valid.clear m) (P.valid.maps j)
  | inr Q => exact Q.strong h j m

end Ricci5.Parcel
