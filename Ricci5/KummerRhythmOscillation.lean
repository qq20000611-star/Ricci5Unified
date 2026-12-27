import Ricci5.KummerRhythmPeriod

/-! # Common Hölder bounds for every slot of the period curve -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Rhythm

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration)
open Panel (Stage)
open Pencil (Stroke)
open MomentFlow (axis raw)
open Kummer.Terminal (Slot)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t r u c M l : ℝ} {s : Slot} {L : Setup}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}

open Kummer.Terminal (Osc Full GlobalU rect_strip)

theorem osc {M : ℝ} {A : Terminal.Jet}
    (p : GlobalU L.slab A M) (b : 0 ≤ M) (k : Terminal.Classical L.slab A) (s : Slot) :
    Osc L.slab.strip (A s) L.p.α (2*M) := by
  cases s with
  | v => simpa using! (Full.value p zero_lt_one b (rect_strip L.slab) k).osc
  | z => simpa using! (Full.first p zero_lt_one b (rect_strip L.slab) k).osc
  | zz => exact (GlobalU.hess p).mono (by linarith)
  | t => exact (GlobalU.rate p).mono (by linarith)

theorem common (L : Setup) (l : ℝ) (i : Fin 3) :
    ∃ M, ∀ X ∈ L.ball l, ∀ s, Osc L.slab.strip (L.field l X i s) L.p.α M := by
  obtain ⟨M,h,g⟩ := (AxialFamily.initial_reg L l i).global
  refine ⟨2*(M+L.budget l),fun X e s =>
    osc (L:=L) (A:=L.field l X i) (g.add (e i).global)
      (add_nonneg h (L.budget_nn l)) (Setup.field_regular e i).1 s⟩

theorem sample (h : X ∈ L.ball l) (a : AxialFamily.Cut L.slab T)
    (i : Fin 3) (s : Slot) :
    Local T L.p.α (fun y => axis L l X y.1 (BaseMetric.height y.2) s i) z := by
  obtain ⟨M,r,g⟩ := AxialFamily.global h i
  refine (AxialFamily.local_read (z:=z) a (GlobalU.sup g s)
    (osc (L:=L) g r (Setup.field_regular h i).1 s)).congr ?_
  filter_upwards [self_mem_nhdsWithin] with y b
  change L.field l X i s (AxialFamily.stamp L.slab T y.1,_) = _
  rw [AxialFamily.stamp_on L.slab b]
  rfl

end Ricci5.Rhythm
