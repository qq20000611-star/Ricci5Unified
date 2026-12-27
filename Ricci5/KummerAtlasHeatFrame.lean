import Ricci5.KummerAtlasHeatRows
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Coordinate frames for a finite rank real bundle over a five-dimensional base -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {X : Type*} [TopologicalSpace X] {J : Type*}

abbrev Section (X J : Type*) := ℝ × X → J → ℝ

/-- Fibre labels can be arbitrary at each point. Smoothness is imposed on
changes of frame, so a global smooth trivialization is unnecessary. -/
structure Frame (X J : Type*) [TopologicalSpace X] where
  chart : OpenPartialHomeomorph X E
  pick : X → (J → ℝ) ≃ₗ[ℝ] (J → ℝ)
  q : Coeff J

def zone (T : ℝ) (X : Type*) := Icc 0 T ×ˢ (univ : Set X)

theorem compact_zone [CompactSpace X] (T : ℝ) : IsCompact (zone T X) :=
  isCompact_Icc.prod isCompact_univ

namespace Frame

variable (a b : Frame X J) {p : ℝ × X}

def map : OpenPartialHomeomorph (ℝ × X) Y := (OpenPartialHomeomorph.refl ℝ).prod a.chart

def between (x : E) : E := b.chart (a.chart.symm x)

def rotate (x : E) := (b.pick (a.chart.symm x)).symm.trans (a.pick (a.chart.symm x))

def view (u : Section X J) (c : J) (z : Y) :=
  a.pick (a.chart.symm z.2) (u (a.map.symm z)) c

def transport (p : ℝ × X) := (b.pick p.2).symm.trans (a.pick p.2)

def matrix (c d : J) (x : E) : ℝ := by
  classical
  exact a.rotate b x (Pi.single d (1:ℝ)) c

theorem source : p ∈ a.map.source ↔ p.2 ∈ a.chart.source :=
  ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩
theorem target : z ∈ a.map.target ↔ z.2 ∈ a.chart.target :=
  ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩
theorem time : a.map p ∈ slab T ↔ p ∈ zone T X :=
  ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩
theorem time' : a.map.symm z ∈ zone T X ↔ z ∈ slab T :=
  ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩

theorem view_at (u : Section X J) (c : J) (h : p ∈ a.map.source) :
    a.view u c (a.map p) = a.pick p.2 (u p) c := by
  unfold view
  rw [a.map.left_inv h]
  change a.pick (a.chart.symm (a.chart p.2)) _ _ = _
  rw [a.chart.left_inv ((a.source).mp h)]

theorem convert_at (h : p ∈ a.map.source) : change (a.between b) (a.map p) = b.map p := by
  change (p.1,b.chart (a.chart.symm (a.chart p.2))) = (p.1,b.chart p.2)
  rw [a.chart.left_inv (a.source.mp h)]

end Frame

end Ricci5.AtlasHeat
