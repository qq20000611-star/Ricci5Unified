import Ricci5.KummerA2Product

/-! # Discrete transverse lattices have a positive uniform separation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

namespace ProductLattice

variable (L : Submodule ℤ Fiber) [DiscreteTopology L] (c : ℝ)

theorem separated : ∃ r > 0, ∀ v ∈ periods L c, normalPart v ≠ 0 → 2*r ≤ ‖normalPart v‖ := by
  have b : ({0} : Set L) ∈ 𝓝 (0:L) := by simp
  obtain ⟨ε,p,e⟩ := Metric.mem_nhds_iff.mp b
  refine ⟨ε/2,half_pos p,?_⟩
  rintro v ⟨_,m⟩ h
  have u : ε ≤ ‖tail v‖ := by
    by_contra! g
    have a : (⟨tail v,m⟩ : L) ∈ Metric.ball (0:L) ε := by
      rw [Metric.mem_ball,dist_zero_right]
      exact g
    have z : (⟨tail v,m⟩ : L) = 0 := e a
    exact tail_ne h (congrArg Subtype.val z)
  linarith [tail_norm v]

variable [IsZLattice ℝ L]

theorem cell : ∃ D ≥ 1, ∀ x : Fiber, ∃ v ∈ L, ‖x-v‖ ≤ D := by
  let b := (IsZLattice.basis L).ofZLatticeBasis ℝ L
  have e : Submodule.span ℤ (Set.range b) = L :=
    (IsZLattice.basis L).ofZLatticeBasis_span ℝ L
  obtain ⟨R,h⟩ := (ZSpan.fundamentalDomain_isBounded b).exists_norm_le
  refine ⟨max R 1,le_max_right _ _,fun x => ⟨(ZSpan.floor b x).val,?_,?_⟩⟩
  · exact e ▸ (ZSpan.floor b x).property
  exact (h _ (ZSpan.fract_mem_fundamentalDomain b x)).trans (le_max_left _ _)

end ProductLattice

end Ricci5.Kummer.AxisHeat
