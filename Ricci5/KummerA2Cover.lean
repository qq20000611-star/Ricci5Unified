import Ricci5.KummerA2Projection
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Distance to the lifted axes of a flat periodic product -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

/-- A fundamental-domain bound and a lower bound on nonzero transverse periods.
No specific choice of lattice basis or fundamental parallelepiped is needed. -/
structure Cover where
  Λ : AddSubgroup E
  R : ℝ
  size : 1 ≤ R
  bounded : ∀ x : E, ∃ v ∈ Λ, ‖x-v‖ ≤ R
  /-- Additional marked axes may be fixed modulo a period. No extra
      translation symmetry of the data is required at these axes. -/
  marks : AddSubgroup E
  contains : Λ ≤ marks
  fixed : ∀ v ∈ marks, v ∈ Λ ∨ v - reflect v ∈ Λ
  ι : ℝ
  injective : 0 < ι
  separated : ∀ v ∈ marks, normalPart v ≠ 0 → 2*ι ≤ ‖normalPart v‖

namespace Cover
variable (L : Cover)

def lattice := normalPart '' (L.marks : Set E)
theorem origin : (0:E) ∈ L.lattice := ⟨0,L.marks.zero_mem,normal_zero⟩
theorem nonempty : L.lattice.Nonempty := ⟨0,L.origin⟩

def distTo (x : E) := Metric.infDist (normalPart x) L.lattice
theorem upper (x : E) {v : E} (e : v ∈ L.marks) :
    L.distTo x ≤ ‖normalPart x - normalPart v‖ := by
  rw [←dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (mem_image_of_mem normalPart e)

theorem lower {x : E} {b : ℝ} (h : ∀ v ∈ L.marks, b ≤ ‖normalPart x - normalPart v‖) :
    b ≤ L.distTo x := by
  apply (Metric.le_infDist L.nonempty).mpr
  rintro _ ⟨v,t,rfl⟩
  rw [dist_eq_norm]; exact h v t

theorem dist_bound (x : E) : L.distTo x ≤ L.R := by
  obtain ⟨v,h,p⟩ := L.bounded x
  exact (L.upper x (L.contains h)).trans (by rw [←normal_sub]; exact (normal_norm _).trans p)

theorem dist_lip (x y : E) : L.distTo y ≤ L.distTo x + ‖y-x‖ :=
  Metric.infDist_le_infDist_add_dist.trans (add_le_add_right (normal_dist _ _) _)

def radius : Radius :=
  ⟨L.distTo,L.R,L.size,fun _ => Metric.infDist_nonneg,L.dist_bound,L.dist_lip⟩

theorem axial (x : E) (u : ℝ) : L.radius.ρ (x+axisPt u) = L.radius.ρ x := by
  change L.distTo _ = L.distTo _
  simp [distTo]

theorem by_mark {v : E} (h : v ∈ L.marks) (x : E) :
    L.radius.ρ (x+v) = L.radius.ρ x := by
  change L.distTo _ = L.distTo _
  apply le_antisymm
  · apply L.lower
    intro w k
    have j := L.upper (x+v) (L.marks.add_mem k h)
    simpa only [normal_add,add_sub_add_right_eq_sub] using j
  apply L.lower
  intro w k
  have j := L.upper x (L.marks.sub_mem k h)
  rw [normal_sub] at j
  rw [normal_add,show normalPart x + normalPart v - normalPart w =
    normalPart x - (normalPart w - normalPart v) by abel]
  exact j

theorem periodic {v : E} (h : v ∈ L.Λ) (x : E) :
    L.radius.ρ (x+v) = L.radius.ρ x := L.by_mark (L.contains h) x

theorem even (x : E) : L.radius.ρ (reflect x) = L.radius.ρ x := by
  have j (x) : L.distTo (reflect x) ≤ L.distTo x := by
    apply L.lower
    intro w k
    have p := L.upper (reflect x) (L.marks.neg_mem k)
    simpa only [normal_neg,normal_invert,neg_sub_neg,norm_sub_rev (normalPart w)] using p
  exact le_antisymm (j x) (by simpa using! j (reflect x))
end Cover

end Ricci5.Kummer.AxisHeat
