import Ricci5.KummerAtlasHeatFamily

/-! # Smooth primary and auxiliary cutoffs with compact carriers in the chart -/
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

open Metric
variable {S : Atlas X J T α}

namespace Patch
variable (v : Patch S B) {p : ℝ × X}

def inner := mask v.z (r:=v.r/4) (s:=v.r/2) (by linarith [v.pos]) (by linarith [v.pos])
def outer := mask v.z (r:=v.r/2) (s:=v.r) (by linarith [v.pos]) (by linarith [v.pos])

theorem smooth : ContDiff ℝ ∞ v.β := v.inner.smooth
theorem smooth' : ContDiff ℝ ∞ v.χ := v.outer.smooth
theorem one (h : p ∈ v.core) : v.β (v.a.map p) = 1 :=
  v.inner.one _ (ball_subset_closedBall h.2)
theorem off (h : z ∉ v.piece) : v.β z = 0 := v.inner.off _ h
theorem retain (h : z ∈ v.piece) : v.χ z = 1 := v.outer.one _ h
theorem small_set : v.piece ⊆ v.big := closedBall_subset_closedBall (by linarith [v.pos])
theorem inside' : v.piece ⊆ v.a.map.target := v.small_set.trans v.inside
theorem compact : IsCompact v.piece := isCompact_closedBall _ _
theorem compact' : IsCompact v.big := isCompact_closedBall _ _

def carrier := v.a.map.symm '' v.piece

theorem compact_carrier : IsCompact v.carrier :=
  v.compact.image_of_continuousOn (v.a.map.continuousOn_symm.mono v.inside')

theorem carrier_mem (h : p ∈ v.carrier) : p ∈ v.a.map.source ∧ v.a.map p ∈ v.piece := by
  obtain ⟨z,x,rfl⟩ := h
  exact ⟨v.a.map.map_target (v.inside' x),by rwa [v.a.map.right_inv (v.inside' x)]⟩

theorem mem_carrier (h : p ∈ v.a.map.source) (j : v.a.map p ∈ v.piece) : p ∈ v.carrier :=
  ⟨_,j,v.a.map.left_inv h⟩

open scoped Classical in
def weight (p : ℝ × X) := if p ∈ v.a.map.source then v.β (v.a.map p) else 0

theorem weight_eq (h : p ∈ v.a.map.source) : v.weight p = v.β (v.a.map p) :=
  ite_eq_left h

theorem weight_one (h : p ∈ v.core) : v.weight p = 1 := (v.weight_eq h.1).trans (v.one h)

theorem weight_off (h : p ∉ v.carrier) : v.weight p = 0 := by
  by_cases j : p ∈ v.a.map.source
  · exact (v.weight_eq j).trans (v.off (fun k => h (v.mem_carrier j k)))
  exact ite_eq_right j

def excess (i j : Ix) (z : Y) := v.χ z * v.a.q.excess i j z

theorem frozen (k : Fraction α) (p : 0 < B) (i j : Ix) :
    Good T α (v.excess i j) ∧ Bdd (slab T) (v.excess i j) (allowance B α) := by
  have r : Active T (v.excess i j) (v.big ∩ slab T) := by
    refine ⟨inter_subset_right,fun z h g => ⟨?_,h⟩⟩
    by_contra w
    apply g
    exact mul_eq_zero_of_left (v.outer.off z w) _
  refine ⟨⟨_,r,v.compact'.inter_right (isClosed_Icc.preimage continuous_fst),fun z e => ⟨?_,
    contDiffAt_id⟩⟩,?_⟩
  · exact (Local.c1 k (v.smooth'.contDiffAt.of_le (by simp))).mul
      ((S.regular _ v.frame _ (v.inside e.1) e.2).excess i j)
  intro z h
  by_cases w : v.excess i j z = 0
  · rw [w,abs_zero]; exact (allow_pos k p).le
  have x := v.small z (r.2 z h w).1 h i j
  rw [excess,abs_mul,abs_of_nonneg (show 0 ≤ v.χ z from v.outer.nonneg z)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (v.outer.bounded z)).trans x

end Patch

end Ricci5.AtlasHeat
