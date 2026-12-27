import Ricci5.KummerReadingPoint

/-! # The physical exterior reader and its normalized tensor equation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

open Lens (inspectAll)
namespace OuterPoint
variable (h : OuterPoint a t x)

def read (a : Stage L) (c t : ℝ) (x : E) : Tensor →ₗ[ℝ] J → Field where
  toFun U j := measure (weight L c t x) (start a.T (span L x) t) (span L x) x (component U j)
  map_add' U V := by funext j y; simp [measure,mul_add]
  map_smul' r U := by funext j y; simp [measure]; ring

def background (a : Stage L) (t : ℝ) (x : E) (z : Y) :=
  let y := (locate a t x).act z
  inspectAll 1 (start a.T (span L x) t) (span L x) x (a.localMetric y.1 y.2)

def law (a : Stage L) (t : ℝ) (x : E) := coefficients
  (fun z => layer (background a t x z) z) (fun z => ProductAtlas.raise (background a t x z) z)

def reader (a : Stage L) (c t : ℝ) (x : E) : Reader FiveManifold J :=
  ⟨early (span L x) t,read a c t x,law a t x⟩

include h

theorem regular_read (q : RegularField a.T L.p.α U) (e : z ∈ slab 1) (m : ‖z.2‖ ≤ 2)
    (c : ℝ) (j : J) : Smooth 1 (read a c t x U j) z :=
  Lens.inspect_smooth (Outside.smooth q (h.clear m) (h.maps e) j) (h.inside z) _

theorem smooth (q : RegularField a.T L.p.α U) (c : ℝ) :
    ((reader a c t x).use U).SmoothOn := by
  intro j z m
  have l := mem_closedBall_zero_iff.mp m.2
  exact h.regular_read q (Weighted.sub _ m) (l.trans (by norm_num)) c j

end OuterPoint

end Ricci5.Reading
