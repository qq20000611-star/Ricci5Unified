import Ricci5.KummerJunctionExterior

/-! # The correct focus and affine point for a displaced core reading -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Junction

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open Lens (zoom inspect inspectAll)
open Voyage (Path rad size Vanish)
open Heart (scale gain)
open Kummer.EHBolt Kummer.Forms
variable {z : Y} {x : E} {t r s T M u v : ℝ} {j : J}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L} {σ g : ℕ → ℝ} {X : ℕ → E}
    {q : C2} {b : Bool} {i₀ : Tip} {d₀ : Bool} {f : ∀ i, Focus (w.index i)} {Q : ℕ → C2}

open BaseMetric (height lateral)
variable {A : ∀ i, Core (w.index i)} {D : Core a}

def visit (D : Core a) (m : z ∈ slab 1) :=
  Microscope.sample D.focus D.shift D.radius z (D.maps m)

def site (D : Core a) (z : Y) := D.p + shrink L • lateral z.2

theorem site_ok (D : Core a) (y : ‖z.2‖ ≤ 2) :
    CapScale.dilate D.mass (site D z) ∈ affineDomain :=
  CapLens.inner D.positive D.small.le (CapLens.moved L D.bound y)

theorem chart (D : Core a) (z : Y) :
    D.origin + D.radius • z.2 =
      flat (D.mass • site D z,angle D.u D.radius z) := by
  have h := D.positive
  apply (CapLens.basis h).injective
  change CapLens.frame D.mass (CapLens.center D.mass D.p D.u + (shrink L*D.mass) • z.2) =
    CapLens.frame D.mass _
  rw [CapLens.location h,CapLens.frame_at h]
  rfl

theorem core_read (D : Core a) (m : z ∈ slab 1) (c : ℝ) (U : Tensor) (j : J) :
    (D.reader c).view U j z =
    D.gain c * Reframe.record D.mass D.b D.d U (visit D m).t (visit D m).u (site D z) j := by
  change D.gain c * live (CapLens.carry D.mass D.b D.d U)
    ((visit D m).t,D.origin + D.radius • z.2) j = _
  rw [chart,Reframe.carry_at D.positive]
  rfl

end Ricci5.Junction
