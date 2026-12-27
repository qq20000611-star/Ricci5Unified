import Ricci5.KummerCoveringPuncture

/-! # Exact price after rescaling a punctured observation -/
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
open Dial.Annulus
open Outside (Stem)
variable {η β : ℝ} {H : Sheet C2} {u : Stroke} {X : ℕ → C2}

def normalizedPrice (Q : Probe a) (U : Tensor) (z : Y) (q : C2) (β : ℝ) (H : Sheet C2)
    (u : Stroke) :=
  price H (capped (Q.radius^2 / patch) β) u q (rawValue (.inl Q) U z)

theorem ring_observed (Q : Probe a) (h : Active a U V) (m : z ∈ Convey.Zone)
    (e : Stem (Dial.Annulus.place Q z) b (Q.radius • q) d)
    (f : Magnify.Matches Q.radius s H (Shelter.actual patch) u.value q)
    (j : Magnify.Related Q.radius s (Rhythm.line L a.l a.H (time Q z)
      (Dial.Annulus.place Q z 0)) u)
    (k : 0 < flatNorm q) (g : H.Sound u.value q) (a₀ : s = Q.radius^2 * β) :
    Observed (.inl Q) U z (shellRadius β (u.value,q)) (normalizedPrice Q U z q β H u) := by
  let v := Rhythm.line L a.l a.H (time Q z) (Dial.Annulus.place Q z 0)
  have t : Mark.Band v.value := h.band (time Q z,Dial.Annulus.place Q z) (maps Q m.1)
  have r := Q.positive
  have x₀ : shellRadius 1 (v.value,Q.radius • q) = Q.radius * shellRadius β (u.value,q) := by
    rw [←j.val,a₀,shell_match r]
  have b₀ := punctured_view h e (maps Q m.1)
  rw [x₀] at b₀
  refine ⟨_,b₀,?_⟩
  refine scale_price (u:=v) (w:=u) (F:=capped (Q.radius^2/patch) β) (P:=punctured)
    f j g.regular (Shelter.actual_sound t e.nonzero _).regular (capped_regular k _ _ _)
    (capped_regular e.nonzero _ _ _) ?_ (rawValue (.inl Q) U z)
  refine Eventually.of_forall fun y => ?_
  rw [a₀]
  exact cut_match r β y.1 y.2

theorem narrow_observed (Q : Probe a) (h : Active a U V) (m : z ∈ Convey.Zone)
    (e : Above Q.x b (Q.radius • q))
    (d₀ : Mark.Band (ink Q z).value) (k : 0 < flatNorm (plane q z))
    (g : Shelter.Far η (ink Q z).value (plane q z))
    (l₀ : flatNorm (Q.radius • plane q z) < patch) :
    Observed (.inl Q) U z (shellRadius (area Q) ((ink Q z).value,plane q z))
      (normalizedPrice Q U z (plane q z) (area Q)
        (Shelter.modelAt (min (tilt Q) η) (area Q)) ((ink Q z).dilate (Dial.Annulus.factor Q))) := by
  have x₀ := Q.valid.clear m.2.le
  obtain ⟨d,r⟩ := (Dial.Annulus.axis Q e z).stem x₀ (l₀.trans (by linarith [fits.fit,fits.pos]))
  have u := Dial.related Q.focus Q.shift Q.radius Q.radius z
  refine ring_observed (u:=((ink Q z).dilate (Dial.Annulus.factor Q))) Q h m r
    (matching Q d₀ k g l₀) u k (Shelter.valid d₀ k _ _) ?_
  have := Q.positive
  rw [Dial.Annulus.area,div_pow]
  field_simp

end Ricci5.Covering
