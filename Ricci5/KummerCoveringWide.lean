import Ricci5.KummerCoveringRing

/-! # The large-scale physical observation in Cartesian coordinates -/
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

open Spoke

theorem wide_observed {Q : Probe a} (e : L.p.m = 1000) (m : z ∈ Convey.Zone) (d₀ : Beyond Q)
    (h : Active a U V) (f : Above Q.x b (Q.radius • q))
    (n : 0 < flatNorm (plane q z)) (u : flatNorm (Q.radius • plane q z) < coreRadius^2) :
    Observed (.inl Q) U z (shellRadius (small Q) ((Spoke.scaled Q z).value,plane q z))
      (normalizedPrice Q U z (plane q z) (small Q)
        (Bearing.sheet (Q.radius^2/patch) (small Q)) (Spoke.scaled Q z)) := by
  have a₁ := Dial.Annulus.axis Q f z
  have k := Q.valid.clear m.2.le
  obtain ⟨v,g⟩ := a₁.stem k u
  have l₀ : 128 * Mark.scale ((Q.radius^2*small Q) • (Spoke.scaled Q z).value) <
      flatNorm (Q.radius • plane q z) := by
    rw [actual Q m]
    exact (away e m d₀).trans_le (distance m a₁)
  have b₀ : Mark.Band (Spoke.scaled Q z).value := by
    have j := (atPoint Q m).band.rescale (inv_pos.mpr (mul_pos (sq_pos_of_pos Q.positive) (tiny Q)))
    rw [←actual Q m,inv_smul_smul₀ (mul_pos (sq_pos_of_pos Q.positive) (tiny Q)).ne'] at j
    exact j
  exact ring_observed (u:=Spoke.scaled Q z) Q h m g (Bearing.matches_raw b₀ Q.positive
    (tiny Q) l₀ _) (related Q z) n (sound n Q.positive b₀ (tiny Q) l₀) rfl

end Ricci5.Covering
