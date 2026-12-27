import Ricci5.KummerFluxMeasurement

/-! # Matching Ricci curvature in the shell and flat sectors -/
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

open Dial.Annulus
variable {b₀ : Tip} {η : ℝ} {q : C2}

theorem shell_corresponds (Q : Probe a) (h : Active a U V) (m : z ∈ Convey.Zone)
    (e : Above Q.x b₀ (Q.radius • q))
    (d : Mark.Band (ink Q z).value) (k : 0 < flatNorm (plane q z))
    (g : Shelter.Far η (ink Q z).value (plane q z))
    (l : flatNorm (Q.radius • plane q z) < patch)
    (j₀ : AtPoint (.inl Q) z U J₀) :
    Corresponds (.inl Q) z Reduction.annulus (label Q η q z) (factor Q) U J₀ := by
  have x := Q.valid.clear m.2.le
  obtain ⟨d₀,r⟩ := (axis Q e z).stem x (l.trans (by linarith [fits.fit,fits.pos]))
  have u := Dial.related Q.focus Q.shift Q.radius Q.radius z
  exact scaled_puncture (w:=(ink Q z).dilate (factor Q)) (x:=Dial.Annulus.place Q z) (t:=time Q z) j₀ h r (maps Q m.1)
    (matching Q d k g l) u

theorem clear_corresponds (Q : Probe a) (h : Active a U V) (m : z ∈ Convey.Zone)
    (k : (project (Dial.Annulus.place Q z)).1 ∈ Kummer.exterior patch)
    (j₀ : AtPoint (.inl Q) z U J₀) (e : Bearing.Point) :
    Corresponds (.inl Q) z Reduction.outer e 0 U J₀ :=
  euclidean (x:=Dial.Annulus.place Q z) (t:=time Q z) j₀ h (Q.valid.clear m.2.le) k (maps Q m.1)
    Q.positive e.2.1 e.2.2 e.1

end Ricci5.Flux

