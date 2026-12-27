import Ricci5.KummerMotionOverlap

/-! # A time-preserving chart with an evolving metric -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.World

open Motion LocalMetric HeatGauge
variable {X : Type*} [TopologicalSpace X] {t s u T : ℝ}
  {p q : ℝ × X} {z y : Z} {x w : Space5} {a b : X}

structure Tile (X : Type*) [TopologicalSpace X] where
  code : ℝ × X → Space5
  read : Z → X
  source : Set (ℝ × X)
  target : Set Z
  openS : IsOpen source
  openT : IsOpen target
  forward : ∀ p ∈ source, (p.1,code p) ∈ target
  back : ∀ z ∈ target, (z.1,read z) ∈ source
  left : ∀ p ∈ source, read (p.1,code p) = p.2
  right : ∀ z ∈ target, code (z.1,read z) = z.2
  continuous : ContinuousOn code source
  inverse : ContinuousOn read target
  metric : Family

namespace Tile
variable (A B : Tile X)

def chart (p : ℝ × X) : Z := (p.1,A.code p)
def point (z : Z) : ℝ × X := (z.1,A.read z)
def trans : Map := B.code ∘ A.point

theorem maps (h : p ∈ A.source) : A.chart p ∈ A.target := A.forward p h
theorem reads (h : z ∈ A.target) : A.point z ∈ A.source := A.back z h
theorem inv (h : p ∈ A.source) : A.point (A.chart p) = p := Prod.ext rfl (A.left p h)
theorem self (h : z ∈ A.target) : A.chart (A.point z) = z := Prod.ext rfl (A.right z h)
theorem chart_at (h : p ∈ A.source) : ContinuousAt A.chart p :=
  continuousAt_fst.prodMk (A.continuous.continuousAt (A.openS.mem_nhds h))
theorem read_at (h : z ∈ A.target) : ContinuousAt A.point z :=
  continuousAt_fst.prodMk (A.inverse.continuousAt (A.openT.mem_nhds h))

theorem relative (h : p ∈ A.source) : move (A.trans B) (A.chart p) = B.chart p := by
  change B.chart (A.point (A.chart p)) = _
  rw [A.inv h]

def homeo : OpenPartialHomeomorph (ℝ × X) Z where
  toFun := A.chart
  invFun := A.point
  source := A.source
  target := A.target
  map_source' := fun _ h => A.maps h
  map_target' := fun _ h => A.reads h
  left_inv' := fun _ h => A.inv h
  right_inv' := fun _ h => A.self h
  open_source := A.openS
  open_target := A.openT
  continuousOn_toFun := fun _ h => (A.chart_at h).continuousWithinAt
  continuousOn_invFun := fun _ h => (A.read_at h).continuousWithinAt

end Tile

end Ricci5.World
