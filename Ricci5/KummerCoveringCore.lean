import Ricci5.KummerCoveringMeasurement
import Ricci5.KummerCoveringBolt

/-! # Exact normalized scalar observation in a collapsing cap -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room sample decode)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order Solution)
open Parcel (Run)
open Pencil (Stroke Sheet)
open AxialFamily (fits patch)
open BaseMetric (height lateral Good)
open Outside (Above project)
open Portal (Active)
open Flux (moment spot center)
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}
    {A₀ A₁ : Site} {P : FiveManifold} {b : Tip} {d : Bool} {q : C2} {v : Spin}

open Dial Dial.Interior

theorem core_observed (Q : Core a) (h : Active a U V) (m : z ∈ Convey.Zone)
    (n : Clear Q z) :
    Observed (.inr Q) U z (radial ((ink Q z).value,plane Q z))
      (price (Meridian.patch Q.d) radial ((ink Q z).dilate (Interior.factor Q)) (plane Q z)
        (rawValue (.inr Q) U z)) := by
  let v := Rhythm.line L a.l a.H (Q.locate.act z).1 (height (Q.locate.act z).2)
  have k := Q.positive
  have f : Mark.Band (ink Q z).value := by
    rw [phase_eq Q z m.1]
    exact (Q.current_band z).rescale (inv_pos.mpr (sq_pos_of_pos k))
  have g : Magnify.Related Q.mass (Q.mass^2) v ((ink Q z).dilate (Interior.factor Q)) := by
    unfold v
    rw [Interior.clock]
    exact related Q.focus Q.shift Q.radius Q.mass z
  have j : radiusSq (Portal.axes Q.mass (lateral (Q.locate.act z).2)) =
      Q.mass^2 * radiusSq (plane Q z) := by rw [lat,Portal.scales k,CapScale.dilate_radius]
  have e := j.trans_lt n.1
  have l₀ : radiusSq (Portal.axes Q.mass (lateral (Q.locate.act z).2)) <
      64 * Mark.scale v.value := by
    rw [j,show v.value = Q.mass^2 • Q.normalized z from (scale Q z m.1).symm,
      Mark.scale_rescale _ k]
    linarith only [mul_lt_mul_of_pos_left n.2 k]
  have t₀ : Mark.Band v.value := h.band (Q.locate.act z) (Q.maps m.1)
  have i := bolt_view (t:=(Q.locate.act z).1) h k (Q.maps m.1) e l₀ Q.b Q.d
  have e₂ : liftedRadius Q.mass (v.value,Q.mass • plane Q z) =
      Q.mass * radial ((ink Q z).value,plane Q z) := by
    rw [←g.val,lifted_scale k]
    rfl
  rw [lat,e₂] at i
  have j₀ := zoom_bolt (u':=(ink Q z).dilate (Interior.factor Q)) t₀ f k g Q.d (plane Q z)
    (rawValue (.inr Q) U z)
  exact ⟨_,i,j₀⟩

end Ricci5.Covering
