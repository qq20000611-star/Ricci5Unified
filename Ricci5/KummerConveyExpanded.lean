import Ricci5.KummerConveyProbe
import Ricci5.KummerGlassScalar

/-! # An estimate on every enlarged cylinder of all shorter stages -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Convey

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens Rescaling
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.Terminal Terminal.Mirror Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {B : ℕ → Stage L} {a : Stage L} {i : ℕ}
    {σ δ θ g : ℕ → ℝ} {X : ℕ → E} {z : Y} {t r : ℝ} {j : J} {U : Tensor}

open Metric

def Zone := {z : Y | z ∈ slab 1 ∧ ‖z.2‖ < 2}

omit [FlatShape] in
theorem window : Glass.Window 1 Zone := by
  refine ⟨one_pos,fun _ m => m.1,fun z h => ?_⟩
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds h.2))

def Expanded (c : ℝ) (a : Stage L) (U : Tensor) (M : ℝ) :=
  ∀ q : RingAt a, ∀ j : J, Glass.Estimate Zone 1 L.p.α M ((Optics.chart c q).view U j)

theorem Expanded.scale {M : ℝ} (u : Expanded c a U M) (h : 0 < t) :
    Expanded c a (t • U) (t*M) := by
  intro q j
  rw [map_smul,Pi.smul_apply]
  exact (u q j).scale one_pos window.sub h

theorem Pair.expanded (k : Pair w B) (m : Tendsto g p atTop) :
    ∀ᶠ i in p, Expanded c (B i) (w.U i) (g i) := by
  let D : Set Y := Icc 0 1 ×ˢ closedBall 0 2
  have b : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have a : D ⊆ slab 1 := fun _ h => h.1
  apply ultra_all (A:=fun i => RingAt (B i))
  intro A
  refine eventually_all.mpr fun j => ?_
  let f := fun i => (Optics.chart c (A i)).view (w.U i) j
  have v (z : Y) (h : z ∈ D) : JetBound p 1 L.p.α f z := by
    have t := k.controls A (a h) (mem_closedBall_zero_iff.mp h.2) false j
    have e : Pair.view w A false j = f := by
      funext i y
      exact one_mul _
    rw [←e]; exact t
  exact (Glass.compact L.p.holder b a v m).mono fun _ t => t.restrict
    (fun _ h => ⟨h.1,mem_closedBall_zero_iff.mpr h.2.le⟩)

end Ricci5.Convey
