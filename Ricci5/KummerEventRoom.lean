import Ricci5.KummerEventTime
import Ricci5.KummerSurveyPacket

/-! # A common interior time interval and radial formula at terminal scales -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Event

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Survey
variable {l : ℝ}
namespace EndScale
variable (a₀ : EndScale w δ l) (m : z ∈ Puncture.domain (-l^2))
include a₀ m

theorem timed : Timed p 1 (time w.toArchive) (fun i => origin (duration L) (δ i) z) δ (Puncture.mark z) :=
  ⟨a₀.pos,Puncture.in_slab _,(time_open a₀ m.1).mono fun _ u => Ioo_subset_Icc_self u⟩

theorem interior : ∀ᶠ i in p,
    (Outside.magnify L.z (duration L) (δ i) z).1 ∈ Ioo 0 (w.index i).T := by
  obtain ⟨A,h,D,d,f⟩ := Filter.mem_prod_iff.mp (time_open a₀ m.1)
  filter_upwards [h] with i u
  have b := @f (i,Puncture.mark z) ⟨u,mem_of_mem_nhdsWithin (Puncture.in_slab z) d⟩
  change ((zoom (origin (duration L) (δ i) z) (δ i) (axisPt L.z)).act (Puncture.mark z)).1
    ∈ Ioo 0 (w.index i).T at b
  rw [Survey.shift] at b
  exact b

omit m in
theorem radial : ∀ᶠ i in p, ρ (Outside.magnify L.z (duration L) (δ i) z).2 =
    δ i * Outer.radius 0 z := by
  have b := a₀.small.mul_const (Outer.radius 0 z)
  rw [zero_mul] at b
  filter_upwards [a₀.pos,b.eventually (ge_mem_nhds physical.injective)] with i k e
  exact local_radius L.z k e

end EndScale

end Ricci5.Event
