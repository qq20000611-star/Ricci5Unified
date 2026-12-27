import Ricci5.KummerCoveringMeasurement

/-! # No scalar correction is needed in the exterior window -/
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

omit [FlatShape] in
theorem price_zero (H : Sheet C2) (u : Stroke) (q : C2) (D : Form Room) :
    price H (fun _ => 0) u q D = 0 := by
  unfold price cost Pencil.data Pencil.ticks Pencil.first Pencil.second Pencil.along
  simp [Residual.Frame.trace]

theorem outside (a : Stage L) (U : Tensor) (t : ℝ) (e : 0 < ρ x)
    (f : (Outside.project x).1 ∈ Kummer.exterior patch) :
    Affordable a U t (Outside.project x) := by
  obtain ⟨o,r⟩ := arc_at (x 0)
  have k := Outside.center e r
  let A := Outside.window ((Outside.positive _).mp e) o
  have l₀ : Good patch A (Outside.project x) := ⟨k.mem,f⟩
  have i : View a U t (Outside.project x) 1 0 := by
    refine ⟨A,l₀,rfl,?_⟩
    exact price_zero _ _ _ _
  apply i.apply
  simp [heightBound,a.small.le]

end Ricci5.Covering
