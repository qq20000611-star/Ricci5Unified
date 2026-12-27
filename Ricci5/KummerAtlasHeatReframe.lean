import Ricci5.KummerAtlasHeatSymbol

/-! # Pullback by a fixed linear normalization preserves the intrinsic equation -/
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

variable {a b : Frame X J} {p : ℝ × X} {u : Section X J}

namespace Frame
variable (a : Frame X J) (L : BasisChange)

def adjust : Frame X J :=
  ⟨a.chart.trans L.toHomeomorph.toOpenPartialHomeomorph,a.pick,a.q.transform L⟩

@[simp] theorem source_adjust : p ∈ (a.adjust L).map.source ↔ p ∈ a.map.source :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,mem_univ _⟩⟩

@[simp] theorem target_adjust : z ∈ (a.adjust L).map.target ↔ change L.symm z ∈ a.map.target :=
  ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_univ _,h.2⟩⟩

theorem map_adjust (p : ℝ × X) : (a.adjust L).map p = change L (a.map p) := rfl

theorem view_adjust (d : J) (u : Section X J) :
    (a.adjust L).view u d = a.view u d ∘ change L.symm := rfl

theorem view_back (u : Section X J) :
    a.view u = fun d => (a.adjust L).view u d ∘ change L := by
  funext d z
  rw [view_adjust,Function.comp_apply,Function.comp_apply,change_inv]

theorem at_adjust : At T (a.adjust L) u p ↔ At T a u p := by
  constructor
  · intro h d
    rw [a.view_back L u]
    exact (h d).comp (g:=L) L.contDiff.contDiffAt
  intro h d
  rw [view_adjust,map_adjust]
  apply Smooth.comp (g:=L.symm) _ L.symm.contDiff.contDiffAt
  rw [change_inv]
  exact h d

theorem op_adjust [Fintype J] (h : At T a u p) :
    (a.adjust L).op T u p = a.op T u p := by
  rw [op,op,a.view_back L u]
  have g := (a.at_adjust L).mpr h
  exact congrArg (a.pick p.2).symm (funext fun d => (a.q.act_transform (z:=a.map p) (U:=(a.adjust L).view u) L g d).symm)

theorem strong_back (k : Fraction α) (h : StrongAt T α (a.adjust L) u p) :
    StrongAt T α a u p := by
  intro d
  rw [a.view_back L u]
  exact (h d).comp (g:=L) k L.contDiff.contDiffAt

end Frame

end Ricci5.AtlasHeat
