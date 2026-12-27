import Ricci5.KummerDialProbe
import Ricci5.KummerShelterSaturation

/-! # An exact truncation of the matching parameter where the angular gauge is constant -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Dial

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
open Microscope (Grid Focus phase actual atTime angle HasOrder sampleSlot)
open Pencil (Stroke)
open Tracking
variable {T : ℝ} {f : Focus a} {H : ∀ i, Focus (B i)} {σ δ : ℕ → ℝ} {v w : Stroke}
    {o : Spin} {N : ℕ} {u : Slot}

open BaseMetric (lateral height)
open AxialFamily (fits)
open Reading (shrink)
open Outside (Above)
namespace Annulus
variable {P : ∀ i, Probe (B i)} {q q₀ : C2} {b₀ : Tip} {η : ℝ}
    {X : ℕ → C2} {h₀ : ℕ → ℝ}

variable (Q : Probe a)
def label (η : ℝ) (q : C2) (z : Y) : Shelter.Label :=
  ((min (tilt Q) η,ink Q z,plane q z),area Q)

theorem matching (m : Mark.Band o) (k : 0 < flatNorm q)
    (g : Shelter.Far η o q) (l : flatNorm (Q.radius • q) < AxialFamily.patch) :
    Magnify.Matches Q.radius (Q.focus.mass^2) (Shelter.modelAt (min (tilt Q) η) (area Q))
      (Shelter.actual AxialFamily.patch) o q := by
  rcases le_total (tilt Q) η with j|j
  · rw [min_eq_left j]
    exact Shelter.matches_full m Q.focus.positive Q.positive fits.pos l
  rw [min_eq_right j]
  exact Shelter.matches_far m Q.focus.positive Q.positive fits.pos l g
    (lt_of_lt_of_le g (mul_le_mul_of_nonneg_right j k.le))

theorem test (h : Portal.Active a U V) (m : z ∈ Convey.Zone)
    (e : Above Q.x b₀ (Q.radius • q))
    (d : Mark.Band (ink Q z).value) (k : 0 < flatNorm (plane q z))
    (g : Shelter.Far η (ink Q z).value (plane q z))
    (l : flatNorm (Q.radius • plane q z) < AxialFamily.patch) :
    Portal.Test (Reduction.annulus.input (label Q η q z,factor Q))
      ((Canvas.sample (component U) (time Q z,place Q z)).dilate Q.radius)
      (Q.radius^2 • live (component V) (time Q z,place Q z)) := by
  have x := Q.valid.clear m.2.le
  obtain ⟨d₀,r⟩ := (axis Q e z).stem x (l.trans (by linarith [fits.fit,fits.pos]))
  have y := h.punctured r (maps Q m.1)
  have u := related Q.focus Q.shift Q.radius Q.radius z
  exact y.test h x (maps Q m.1) (Shelter.valid d k _ _) (matching Q d k g l) u rfl

end Annulus

end Ricci5.Dial
