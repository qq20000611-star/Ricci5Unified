import Ricci5.KummerA2Cover

/-! # Local Euclidean formula for the radius and characterization of its zero set -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

namespace Cover
variable (L : Cover)

theorem chart (x : E) (d : ‖normalPart x‖ ≤ L.ι) :
    L.radius.ρ x = ‖normalPart x‖ := by
  apply le_antisymm
  · simpa only [normal_zero,sub_zero] using! L.upper x L.marks.zero_mem
  apply L.lower
  intro v e
  by_cases j : normalPart v = 0
  · simp [j]
  have t := norm_sub_le (normalPart x) (normalPart x - normalPart v)
  rw [sub_sub_cancel] at t
  linarith [L.separated v e j]

theorem near_period {x : E} (p : L.radius.ρ x < L.ι) :
    ∃ v ∈ L.marks, ‖normalPart (x-v)‖ < L.ι := by
  by_contra! h
  apply not_le.mpr p
  apply L.lower
  exact fun v j => by rw [←normal_sub]; exact h v j

theorem representative {x : E} (p : L.radius.ρ x < L.ι) :
    ∃ v ∈ L.marks, L.radius.ρ x = ‖normalPart (x-v)‖ := by
  obtain ⟨v,j,h⟩ := L.near_period p
  have u := L.by_mark j (x-v)
  rw [sub_add_cancel] at u
  exact ⟨v,j,u.trans (L.chart _ h.le)⟩

theorem zero_iff (x : E) : L.radius.ρ x = 0 ↔ ∃ v ∈ L.marks, ∃ u, x = axisPt u + v := by
  constructor
  · intro j
    obtain ⟨v,p,e⟩ := L.representative (x:=x) (by rw [j]; exact L.injective)
    rw [j,normal_sub,eq_comm,norm_eq_zero,sub_eq_zero] at e
    exact ⟨v,p,same_normal e⟩
  rintro ⟨v,p,u,rfl⟩
  rw [L.by_mark p,L.chart _ (by rw [normal_axis,norm_zero]; exact L.injective.le),
    normal_axis,norm_zero]

theorem preserves_translation {v : E} (j : v ∈ L.Λ) :
    Preserves (translate v) L.radius := L.periodic j

theorem preserves_inversion : Preserves inversion L.radius := by
  intro x
  change L.radius.ρ (reflect x + 0) = _
  rw [add_zero,L.even]
end Cover

end Ricci5.Kummer.AxisHeat
