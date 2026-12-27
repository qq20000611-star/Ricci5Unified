import Ricci5.KummerCapLensTransfer

/-! # Naturality of the frozen Lichnerowicz operator in the scaled cap frame -/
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

theorem heat_site (g : 0 < r) (m : lateral (frame r x) ∈ affineDomain)
    (l : height (frame r x) ∈ a.map.target) (h : Admissible T α W)
    (u : RegularField T α U) (w : RegularField T α W) (k : Fraction α) (e : t ∈ Icc 0 T) :
    heat T (carry r b d U) (layer (carry r b d W)) (raise (carry r b d W)) (t,x) =
      assign (frame r) (action W U (site b d a) T t (frame r x)) := by
  have n := at_site m l b d
  obtain ⟨A,C,_⟩ := h.point _ (t,frame r x) n e
  have f := carry_smooth (b:=b) (d:=d) m w k h.time e
  exact (transports g m l U).heat_eq (G:=layer (carry r b d W))
    (H:=layer ((site b d a).take W)) (B:=raise (carry r b d W))
    (D:=raise ((site b d a).take W)) h.time e (carry_smooth m u k h.time e)
    (fun j => (u _ (t,frame r x) n e j).smooth.self_of_nhdsWithin e)
    ((transports g m l W).jet f A)
    (layer_metric f (carry_positive g m h e)) (layer_metric A C)

theorem site_point (b : Tip) (d : Bool) (a : Arc) (x : E) :
    (site b d a).chart.symm x = point b d x := by
  simpa only [BaseMetric.split,point] using CapRead.realPoint_eq b d a (lateral x) (height x)

theorem by_pick (r : ℝ) (b : Tip) (d : Bool) (U : Tensor) (t : ℝ) (x : E) :
    let y := frame r x
    let P := point b d y
    let A := site b d (arc_at (height y)).choose
    live (carry r b d U) (t,x) = assign (frame r) (A.pick P (U (t,P))) := rfl

end Ricci5.CapLens
