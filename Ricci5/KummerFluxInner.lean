import Ricci5.KummerFluxMeasurement

/-! # Matching the Ricci observable on the inner ALE model -/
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
open Pencil (Stroke Sheet)
open AxialFamily (fits patch)
open BaseMetric (height lateral Good)
open Outside (Above project)
open Portal (Active)
variable {J₀ : ℝ} {P : FiveManifold} {C : ℕ → ℝ}

open Dial Dial.Interior

theorem bolt_corresponds (Q : Core a) (h : Active a U V) (m : z ∈ Convey.Zone)
    (n : Clear Q z) (j₀ : AtPoint (.inr Q) z U J₀) :
    Corresponds (.inr Q) z (Reduction.cap Q.d) (ink Q z,plane Q z) (factor Q) U J₀ := by
  let v := Rhythm.line L a.l a.H (Q.locate.act z).1 (height (Q.locate.act z).2)
  have k := Q.positive
  have f : Mark.Band (ink Q z).value := by
    rw [phase_eq Q z m.1]
    exact (Q.current_band z).rescale (inv_pos.mpr (sq_pos_of_pos k))
  have g : Magnify.Related Q.mass (Q.mass^2) v ((ink Q z).dilate (factor Q)) := by
    unfold v
    rw [Interior.clock]
    exact related Q.focus Q.shift Q.radius Q.mass z
  have j : radiusSq (Portal.axes Q.mass (lateral (Q.locate.act z).2)) =
      Q.mass^2 * radiusSq (plane Q z) := by rw [lat,Portal.scales k,CapScale.dilate_radius]
  have e := j.trans_lt n.1
  have l : radiusSq (Portal.axes Q.mass (lateral (Q.locate.act z).2)) <
      64 * Mark.scale v.value := by
    rw [j,show v.value = Q.mass^2 • Q.normalized z from (scale Q z m.1).symm,
      Mark.scale_rescale _ k]
    linarith only [mul_lt_mul_of_pos_left n.2 k]
  have u : Portal.Law a.T (Portal.pulled Q.mass Q.d) v _ _ (Q.locate.act z) :=
    h.cap k Q.b Q.d (Q.maps m.1) e l
  have d := magnify (w:=(ink Q z).dilate (factor Q)) u.toReady (Portal.match_cap f k Q.d _) g (lat Q z)
  have y := on_bolt (t:=(Q.locate.act z).1) (r:=Q.mass) (b:=Q.b) (d:=Q.d) (x:=(Q.locate.act z).2) j₀ h k (Q.maps m.1) e l
  rw [Corresponds,y]
  exact d

end Ricci5.Flux
