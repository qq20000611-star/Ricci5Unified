import Ricci5.KummerOuterPhysical
import Ricci5.KummerFlatUnits

/-! # The singular set consists exactly of the sixteen marked Kummer axes -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

open Kummer
open Kummer.AxisHeat.ProductLattice (tail)
variable [FlatShape]

theorem half_marks (x : Hopf.Source) : (∃! b : Tip, halfPeriod b = wrap x) ↔
    ∀ i, ∃ k : ℤ, 2*toBasis x i = k := by
  have h : -wrap x = wrap x ↔ PeriodMap.projection toBasis (x+x) = 0 := by
    have d : PeriodMap.projection toBasis (x+x) = wrap x + wrap x := by
      rw [PeriodMap.projection,map_add,basisWrap_add]
      rfl
    rw [d]
    exact ⟨fun p => by simpa using congrArg (· + wrap x) p.symm,
      fun p => by simpa using congrArg (-wrap x + ·) p.symm⟩
  rw [← fixed_iff_halfPeriod,h,PeriodMap.deck,map_add]
  constructor
  · rintro ⟨n,d⟩ i
    exact ⟨n i,by rw [two_mul]; exact congrFun d i⟩
  intro g
  choose n d using g
  exact ⟨n,funext fun i => by simpa only [Pi.add_apply,two_mul] using d i⟩

omit [FlatShape] in
theorem tail_axis (t : ℝ) : tail (axisPt t) = 0 := by
  ext i; simp [axisPt,e]

theorem physical_tips (x : E) :
    physical.radius.ρ x = 0 ↔ ∃! b : Tip, halfPeriod b = wrap (tail x) := by
  rw [physical.zero_iff,half_marks]
  constructor
  · rintro ⟨v,h,u,rfl⟩
    rw [map_add,tail_axis,zero_add]
    exact ((physical_mem v).mp h).2
  intro d
  have j : normalPart x ∈ physical.Λ := (physical_mem _).mpr
    ⟨⟨0,by simp [normal_apply]⟩,by rwa [normalPart,map_sub,tail_axis,sub_zero]⟩
  exact ⟨normalPart x,j,x 0,by unfold normalPart; abel⟩

end Ricci5.Outer
