import Ricci5.KummerA2OrbifoldProjection

/-! # Identification of the orbifold and descent of the even heat components -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

namespace ProductLattice
open PeriodMap
variable (L : Submodule ℤ Fiber) [DiscreteTopology L] [IsZLattice ℝ L] {c : ℝ} (p : 0 < c)

theorem project_eq {x y : E} (e : proj L c x = proj L c y) :
    (simultaneous L p).project x = (simultaneous L p).project y := by
  let f := simultaneous L p
  have a (z : E) (h : x-z ∈ periods L c) : f.project x = f.project z := by
    have j : f.moves z x := Or.inl ⟨x-z,h,by abel⟩
    exact (Quot.sound j).symm
  rcases (proj_eq L _ _).mp e with m|m
  · exact a y m
  have j : f.moves y (reflect y) := Or.inr rfl
  exact (a _ m).trans (Quot.sound j).symm

def orbifold : (simultaneous L p).orbifold ≃ AddCircle c × FlatQuotient :=
  Equiv.ofBijective (quotient L p) (by
    constructor
    · intro x y
      induction x using Quot.inductionOn with
      | _ x =>
        induction y using Quot.inductionOn with
        | _ y => exact fun h => project_eq L p h
    intro x
    obtain ⟨y,h⟩ := onto L x
    exact ⟨(simultaneous L p).project y,h⟩)

theorem orbifold_mk (x : E) :
    orbifold L p ((simultaneous L p).project x) = proj L c x := rfl

theorem even {V : Tower} (h : Component (simultaneous L p) .even V) :
    ∃ f g : ℝ → AddCircle c × FlatQuotient → ℝ, ∀ z : Y,
      V [] z = f z.1 (proj L c z.2) ∧ P V z = g z.1 (proj L c z.2) := by
  obtain ⟨f,g,m⟩ := h.descends
  refine ⟨fun t => f t ∘ (orbifold L p).symm,fun t => g t ∘ (orbifold L p).symm,?_⟩
  intro z
  simp only [Function.comp_apply,←orbifold_mk L p (z.2),Equiv.symm_apply_apply]
  exact m z

end ProductLattice

end Ricci5.Kummer.AxisHeat
