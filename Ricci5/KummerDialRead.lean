import Ricci5.KummerDialCoordinates

/-! # Physical two-jet test in the inner region -/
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
open Reading (shrink)
open AxialFamily (patch)
variable {C : ∀ n, Core (B n)} {d : Bool} {q : C2}
namespace Interior

variable (Q : Core a)
def Clear (z : Y) :=
  Q.mass^2 * radiusSq (plane Q z) < AxialFamily.patch ∧
  Q.mass * radiusSq (plane Q z) < 64 * Mark.scale (Q.normalized z)

theorem test (h : Portal.Active a U V) (m : z ∈ slab 1) (n : Clear Q z) :
    Portal.Test ((Reduction.cap Q.d).input ((ink Q z,plane Q z),factor Q))
      ((Canvas.sample (CapLens.carry Q.mass Q.b Q.d U) (Q.locate.act z)).dilate Q.mass)
      (Q.mass^2 • live (CapLens.carry Q.mass Q.b Q.d V) (Q.locate.act z)) := by
  let v := Rhythm.line L a.l a.H (Q.locate.act z).1 (height (Q.locate.act z).2)
  have k := Q.positive
  have f : Mark.Band (ink Q z).value := by
    rw [phase_eq Q z m]
    exact (Q.current_band z).rescale (inv_pos.mpr (sq_pos_of_pos k))
  have g : Magnify.Related Q.mass (Q.mass^2) v ((ink Q z).dilate (factor Q)) := by
    unfold v
    rw [clock]
    exact related Q.focus Q.shift Q.radius Q.mass z
  have j : radiusSq (Portal.axes Q.mass (lateral (Q.locate.act z).2)) =
      Q.mass^2 * radiusSq (plane Q z) := by rw [lat,Portal.scales k,CapScale.dilate_radius]
  have e := j.trans_lt n.1
  have l : radiusSq (Portal.axes Q.mass (lateral (Q.locate.act z).2)) <
      64 * Mark.scale v.value := by
    rw [j,show v.value = Q.mass^2 • Q.normalized z from (scale Q z m).symm,Mark.scale_rescale _ k]
    linarith only [mul_lt_mul_of_pos_left n.2 k]
  have u : Portal.Law a.T (Portal.pulled Q.mass Q.d) v _ _ (Q.locate.act z) :=
    h.cap k Q.b Q.d (Q.maps m) e l
  exact u.test (Meridian.patch_sound f _ Q.d) (Portal.match_cap f k Q.d _) g (lat Q z)

end Interior

end Ricci5.Dial
