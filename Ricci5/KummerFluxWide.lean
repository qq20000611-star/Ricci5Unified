import Ricci5.KummerFluxMeasurement

/-! # Matching Ricci curvature on the exterior transition model -/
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

open Spoke
open Dial.Annulus (time plane)
variable {b₀ : Tip} {q : C2} {Q : Probe a}

theorem wide_corresponds (e : L.p.m = 1000) (m : z ∈ Convey.Zone) (d : Beyond Q)
    (h : Active a U V) (f : Above Q.x b₀ (Q.radius • q))
    (u : flatNorm (Q.radius • plane q z) < coreRadius^2)
    (j₀ : AtPoint (.inl Q) z U J₀) :
    Corresponds (.inl Q) z Reduction.outer (label Q q z) (small Q) U J₀ := by
  have a₁ := Dial.Annulus.axis Q f z
  have k := Q.valid.clear m.2.le
  obtain ⟨v,g⟩ := a₁.stem k u
  have l : 128 * Mark.scale ((Q.radius^2*small Q) • (Spoke.scaled Q z).value) <
      flatNorm (Q.radius • plane q z) := by
    rw [actual Q m]
    exact (away e m d).trans_le (distance m a₁)
  have b : Mark.Band (Spoke.scaled Q z).value := by
    have j := (atPoint Q m).band.rescale (inv_pos.mpr (mul_pos (sq_pos_of_pos Q.positive) (tiny Q)))
    rw [←actual Q m,inv_smul_smul₀ (mul_pos (sq_pos_of_pos Q.positive) (tiny Q)).ne'] at j
    exact j
  exact scaled_puncture (w:=Spoke.scaled Q z) (x:=Dial.Annulus.place Q z) (t:=time Q z) j₀ h g
    (Dial.Annulus.maps Q m.1) (Bearing.matches_raw b Q.positive (tiny Q) l _) (related Q z)

end Ricci5.Flux
