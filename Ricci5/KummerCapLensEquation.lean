import Ricci5.KummerCapLensReader

/-! # The rescaled equation including both feedback and tuning -/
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

namespace Core
variable (A : Core i)

variable {n : ℕ} {f : Outside.Modes n}

theorem current_band (z : Y) : Mark.Band (A.current z) :=
  i.valid.ready.band (A.locate.act z).1 (A.atPoint z).2

theorem frozen_regular {v : ALE.Spin} (h : Mark.Band v) (k : Fraction α) (u : 0 < T) :
    RegularField T α (Frozen.model AxialFamily.fits v) := by
  unfold Frozen.model
  exact BaseMetric.regular AxialFamily.fits k u (Frozen.constant h T α)

theorem background_regular (z : Y) : RegularField i.T L.p.α (A.model z) :=
  frozen_regular (A.current_band z) L.p.holder i.cut.pos

theorem admissible (z : Y) : Admissible i.T L.p.α (A.model z) :=
  Frozen.admissible AxialFamily.fits (A.current_band z) L.p.holder i.cut.pos

theorem symbol (e : z ∈ slab 1) (m : ‖z.2‖ ≤ 2) : pos A.law z := by
  have l : (ProductAtlas.sq (live (A.background z) z)).PosDef := by
    rw [background,Lens.live_all,one_smul]
    exact carry_positive A.positive (A.clear m) (A.admissible z) (A.maps e)
  exact ProductAtlas.elliptic (G:=fun y => layer (A.background y) y)
    (B:=fun y => ProductAtlas.raise (A.background y) y)
    (layer_metric (z:=z) (U:=A.background z) (T:=1) (fun j =>
      Lens.inspect_smooth (A.strong (A.background_regular z) e m j) (A.inside z) 1) l)

def rhs (W U : Tensor) {n : ℕ} (f : Outside.Modes n) :=
  W+i.pulse n f+CapWrite.reaction AxialFamily.fits i.path i.T U

theorem equation (h : i.Reply W f U) (e : z ∈ slab 1) (m : ‖z.2‖ ≤ 2) :
    heat i.T (carry A.mass A.b A.d U) (layer (A.movedMetric z)) (raise (A.movedMetric z))
        (A.locate.act z) =
      live (carry A.mass A.b A.d (rhs (i:=i) W U f)) (A.locate.act z) := by
  let y := A.locate.act z
  let x := frame A.mass y.2
  let a := (arc_at (height x)).choose
  have l : height x ∈ a.map.target := (arc_at _).choose_spec
  let B := site A.b A.d a
  have k : x ∈ B.chart.target := at_site (A.clear m) l _ _
  have g := h.localEquation B (t:=y.1) (A.maps e) (B.chart.map_target k)
  rw [B.chart.right_inv k,show B.chart.symm x = point A.b A.d x from site_point _ _ _ _] at g
  exact (heat_site A.positive (A.clear m) l (A.admissible z) h.regular
    (A.background_regular z) L.p.holder (A.maps e)).trans (congrArg (assign (frame A.mass)) g)

theorem action (h : i.Reply W f U) (e : z ∈ slab 1) (m : ‖z.2‖ ≤ 2) (c : ℝ) (j : J) :
    A.law.act 1 (A.read c U) j z =
      A.radius^2 * A.read c (rhs (i:=i) W U f) j z := by
  refine (OuterPoint.local_act A.background _ _ _).trans ?_
  refine (Lens.scale_act (U:=carry A.mass A.b A.d U) (W:=A.movedMetric z)
    (t:=A.shift) (r:=A.radius) (x:=A.origin) (z:=z) (S:=i.T) (A.strong h.regular e m)
    (A.strong (A.background_regular z) e m) (A.inside z) one_pos e (A.gain c) j).trans ?_
  change A.gain c * A.radius^2 * heat _ _ _ _ (A.locate.act z) j =
    A.radius^2 * (A.gain c * live (carry A.mass A.b A.d (rhs (i:=i) W U f)) (A.locate.act z) j)
  rw [A.equation h e m]
  rw [mul_comm (A.gain c),mul_assoc]

end Core

end Ricci5.CapLens
