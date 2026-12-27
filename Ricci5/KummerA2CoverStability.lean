import Ricci5.KummerA2ProjectedHeat

/-! # Stability on a product of an axial circle and a flat transverse torus -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {F H : Field} {G : Ix → Field} {D D' : Set Y}
  {T α θ p M N s : ℝ} {c : Parity} {L : Cover}

theorem reflect_product (x : E) : reflect x = axisPt (x 0) + axisPt (x 0) - x := by
  ext i
  by_cases h : i=0
  · subst i
    simp [reflectSign,axisPt,e]
  simp [reflectSign,axisPt,e,h]

/-- For a direct product lattice the axial component of a period is
    a period. This suffices even for a nonrectangular transverse lattice. -/
theorem Cover.stable_of_product (h : ∀ v ∈ L.Λ, axisPt (v 0) ∈ L.Λ) : L.Stable := by
  intro v hv
  rw [reflect_product]
  exact L.Λ.sub_mem (L.Λ.add_mem (h _ hv) (h _ hv)) hv

theorem unit_stable : unitCover.Stable := by
  intro v hv i
  obtain ⟨k,hk⟩ := hv i
  by_cases h : i=0
  · exact ⟨k,by simp [reflectSign,h,h ▸ hk]⟩
  exact ⟨-k,by simp [reflectSign,h,hk]⟩

end Ricci5.Kummer.AxisHeat
