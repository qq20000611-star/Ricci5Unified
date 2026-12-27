import Ricci5.KummerWorldContinue

/-! # The smooth atlas of a single spacetime slice -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.World

open Motion LocalMetric HeatGauge
variable {X : Type*} [TopologicalSpace X] {t s u T : ℝ}
  {p q : ℝ × X} {z y : Z} {x w : Space5} {a b : X}

variable {A B C : Tile X} {U : Set ℝ} {F G : Map}

open Metric
variable {f g : ℝ → X} {L : Atlas X U} {I K : Set ℝ}

variable {D : Strip X U} {σ : Space5 → X} {P Q : Space5 → Space5}

open scoped Manifold

def Fibre {X : Type*} [TopologicalSpace X] {U : Set ℝ} (_D : Strip X U)
    {s : ℝ} (_ : s ∈ U) := X

variable (D : Strip X U) (k : s ∈ U)
namespace Fibre

instance topo : TopologicalSpace (Fibre D k) := inferInstanceAs (TopologicalSpace X)
instance comp [CompactSpace X] : CompactSpace (Fibre D k) := inferInstanceAs (CompactSpace X)
instance haus [T2Space X] : T2Space (Fibre D k) := inferInstanceAs (T2Space X)

def chart (A : Tile X) : OpenPartialHomeomorph (Fibre D k) Space5 where
  toFun x := A.code (s,x)
  invFun x := A.read (s,x)
  source := {x | (s,x) ∈ A.source}
  target := {y | (s,y) ∈ A.target}
  map_source' := fun x h => A.maps (p:=(s,x)) h
  map_target' := fun x h => A.reads (z:=(s,x)) h
  left_inv' := fun x h => A.left (s,x) h
  right_inv' := fun x h => A.right (s,x) h
  open_source := A.openS.preimage (show Continuous (fun x : X => (s,x)) by fun_prop)
  open_target := A.openT.preimage (show Continuous (fun x : Space5 => (s,x)) by fun_prop)
  continuousOn_toFun := A.continuous.comp
    (show Continuous (fun x : X => (s,x)) by fun_prop).continuousOn fun _ h => h
  continuousOn_invFun := A.inverse.comp
    (show Continuous (fun x : Space5 => (s,x)) by fun_prop).continuousOn fun _ h => h

def tile (x : Fibre D k) := (D.covers (s,x) k).choose

theorem mem (x : Fibre D k) : tile D k x ∈ D.tiles := (D.covers (s,x) k).choose_spec.1
theorem contains (x : Fibre D k) : (s,x) ∈ (tile D k x).source :=
  (D.covers (s,x) k).choose_spec.2

instance charted : ChartedSpace Space5 (Fibre D k) where
  atlas := chart D k '' D.tiles
  chartAt x := chart D k (tile D k x)
  mem_chart_source := contains D k
  chart_mem_atlas x := ⟨_,mem D k x,rfl⟩

instance smooth : IsManifold 𝓘(ℝ,Space5) ∞ (Fibre D k) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨A,m,rfl⟩ ⟨B,n,rfl⟩ x h
  have w : x ∈ ((chart D k A).symm.trans (chart D k B)).source := h.1
  have e := D.overlap A m B n (s,x) w.1 w.2
  exact (sl_smooth e.smooth).contDiffWithinAt

end Fibre

end Ricci5.World
