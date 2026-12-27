import Ricci5.KummerCapLensState

/-! # A single elliptic limit for all three coefficient arrays on the core -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable [FlatShape] {b : Tip} {d : Bool} {p q : C2} {U W : Tensor}
  {x : E} {z : Y} {a : Arc} {r s t T α : ℝ}

open Cylinder
variable {D : E →L[ℝ] E} {V H : J → Field} {B : E ≃L[ℝ] E}

open Reading Panel AxialFamily
open Lens (zoom inspectAll)
open Outside (duration duration_pos)
open Metric
variable {L : Main.Setup} {i : Stage L} {c u v w : ℝ}

open BaseMetric (stack value_stack)
open CapScale (dilate dilate_radius)
open ALE (Spin)
variable {o : Spin} {R S : ℝ}

open Microscope
open Horizon (State)
open Tracking (Track)
namespace Core
variable (a : Core i)
variable {I : Type*} {l : Filter I} {A : I → Stage L} {Q : ∀ n, Core (A n)}

def fixed (L : Main.Setup) (o : Spin) (p : C2) (z : Y) :=
  Horizon.pair (metric (shrink L) (o,p)) z.2

def limitLaw (L : Main.Setup) (o : Spin) (p : C2) := Tracking.law (fixed L o p)

theorem extract (P : Ultrafilter I) (m : Tendsto (fun n => (A n).l) P (𝓝[>] 0))
    (Q : ∀ n, Core (A n)) : ∃ o p, Along P Q o p := by
  obtain ⟨o,w,t⟩ := Grid.select P (fun n => (Q n).focus)
  obtain ⟨p,_,d⟩ := ultra_compact (p:=P) (u:=fun n => (Q n).p)
    (isCompact_closedBall (0:C2) 4) (Eventually.of_forall fun n =>
      mem_closedBall_zero_iff.mpr (Q n).bound)
  exact ⟨_,_,m,t,d,Mark.allowed w⟩

theorem limit_positive (L : Main.Setup) (h : Mark.Band o) (p : C2) (z : Y) :
    pos (limitLaw L o p) z := by
  have r : ContDiffAt ℝ ∞ (metric (shrink L) (o,p)) z.2 :=
    (regular h (shrink L) p z.2).comp (f:=fun y => ((o,p),y)) _
      (contDiffAt_const.prodMk contDiffAt_id)
  exact Tracking.elliptic (Q:=fixed L o p) r (definite h _ _ _) rfl

variable (h : Along l Q o p)
include h

theorem Along.state (z : Y) :
    Track l 1 L.p.α (fun n => (Q n).coeffs) z (fixed L o p z) :=
  Tracking.profile (m:=metric (shrink L)) L.p.holder
    ((h.mark z).prod (Tracking.const h.plane _ _ _))
    (regular h.band _ _ _) (definite h.band _ _ _) (h.germ z)

theorem Along.control (z : Y) :
    OperatorBound l 1 L.p.α (fun n => (Q n).law) z :=
  Tracking.control (Q:=fixed L o p) (h.state z)

theorem Along.limit (z : Y) :
    OperatorLimit l 1 (fun n => (Q n).law) (limitLaw L o p) z :=
  Tracking.convergence (Q:=fixed L o p) (h.state z)

end Core

end Ricci5.CapLens
