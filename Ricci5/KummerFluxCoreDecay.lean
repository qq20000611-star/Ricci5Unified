import Ricci5.KummerFluxInner
import Ricci5.KummerFluxReading

/-! # Vanishing weighted Ricci energy in all inner observations -/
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

open Reading (shrink)
open Dial Dial.Interior
open Microscope (Grid)

theorem inner_rate (m : L.p.m = 1000) (w : Run L order p)
    (Q : ∀ i, Core (w.index i)) :
    w.Rate (fun i => .inr (Q i)) (fun i => factor (Q i)) (fun i => factor (Q i)^2) := by
  refine ⟨core_weight w Q,Grid.inner (fun i => (Q i).focus) w.small,?_⟩
  apply (drop (price m) w.small (fun i => (Q i).focus)).congr'
  filter_upwards with i
  let f := (Q i).focus
  change f.mass^3 / (f.extent^2*f.size^(order+1)) / Safety.budget (w.index i).l =
    (Safety.budget (w.index i).l / (f.mass / f.size^(order+1)))⁻¹ * (f.mass / f.extent)^2
  rw [inv_div]
  ring

theorem inner_decay (m : L.p.m = 1000) (w : Run L order p)
    (Q : ∀ i, Core (w.index i)) (c : Recorded w (fun i => .inr (Q i)) C) :
    Decays p (fun i => .inr (Q i)) C := by
  obtain ⟨z,g,j⟩ := select (B:=w.index) p (fun i => .inr (Q i))
  obtain ⟨o,q,h⟩ := Core.extract p w.small Q
  obtain ⟨d,k⟩ : ∃ d, ∀ᶠ i in p, (Q i).d = d := by
    by_cases b : ∀ᶠ i in p, (Q i).d = true
    · exact ⟨true,b⟩
    exact ⟨false,(Ultrafilter.eventually_not.mpr b).mono fun i t => Bool.eq_false_iff.mpr t⟩
  obtain ⟨v,u,f⟩ := Dial.track (Core.window w.small Q z) g.1
  apply transfer (r:=(shrink L)⁻¹) (F:=target w Q) m w _ g j (fun _ => rfl)
    (inner_rate m w Q) (f.prod (Interior.place h z)) (core_model u d)
    (fun _ _ => rfl) c
  filter_upwards [clear h z,Parcel.Run.zone (p:=p) g,joint_fst.eventually k] with y a b t h₀ h₁
  rw [←t]
  exact bolt_corresponds (Q y.1) h₀ b a h₁

end Ricci5.Flux

