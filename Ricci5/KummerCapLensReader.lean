import Ricci5.KummerCapLensCore

/-! # Normalized core samples and frozen coefficients -/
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

open Weighted

def read (c : ℝ) : Tensor →ₗ[ℝ] J → Field where
  toFun U := inspectAll (A.gain c) A.shift A.radius A.origin (carry A.mass A.b A.d U)
  map_add' U W := by
    funext j z
    let y := A.locate.act z
    let P := point A.b A.d (frame A.mass y.2)
    let B := site A.b A.d (arc_at (height (frame A.mass y.2))).choose
    let f := (assign (frame A.mass)).comp (B.pick P).toLinearMap
    change A.gain c * f (U (y.1,P) + W (y.1,P)) j =
      A.gain c * f (U (y.1,P)) j + A.gain c * f (W (y.1,P)) j
    rw [map_add,Pi.add_apply,mul_add]
  map_smul' r U := by
    funext j z
    let y := A.locate.act z
    let P := point A.b A.d (frame A.mass y.2)
    let B := site A.b A.d (arc_at (height (frame A.mass y.2))).choose
    let f := (assign (frame A.mass)).comp (B.pick P).toLinearMap
    change A.gain c * f (r • U (y.1,P)) j = r * (A.gain c * f (U (y.1,P)) j)
    rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]

def atPoint (z : Y) := point A.b A.d (frame A.mass (A.locate.act z).2)
def current (z : Y) := i.path (A.locate.act z).1 (A.atPoint z).2
def model (z : Y) := Frozen.model AxialFamily.fits (A.current z)
def movedMetric (z : Y) := carry A.mass A.b A.d (A.model z)
def background (z : Y) := inspectAll 1 A.shift A.radius A.origin (A.movedMetric z)
def law := coefficients (fun z => layer (A.background z) z)
    (fun z => ProductAtlas.raise (A.background z) z)

def reader (c : ℝ) : Reader FiveManifold J := ⟨early A.radius A.t,A.read c,A.law⟩

theorem strong (h : RegularField i.T L.p.α U) (e : z ∈ slab 1) (m : ‖z.2‖ ≤ 2) (j : J) :
    Smooth i.T (carry A.mass A.b A.d U j) (A.locate.act z) :=
  carry_smooth (A.clear m) h L.p.holder i.cut.pos (A.maps e) j

theorem smooth (h : RegularField i.T L.p.α U) (c : ℝ) :
    ((A.reader c).use U).SmoothOn := by
  intro j z m
  exact Lens.inspect_smooth (A.strong h (Weighted.sub _ m)
    ((mem_closedBall_zero_iff.mp m.2).trans (by norm_num)) j) (A.inside z) _

end Core

end Ricci5.CapLens
