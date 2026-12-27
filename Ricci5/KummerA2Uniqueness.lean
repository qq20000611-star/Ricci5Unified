import Ricci5.KummerA2Maximum
import Ricci5.KummerA2RestEquation

/-! # Uniqueness of the zero-initial periodic forward solution -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {T : ℝ} {V W : Tower} {L : Cover} {F G : Field}

structure Forward (L : Cover) (T : ℝ) (V : Tower) (F : Field) : Prop extends Solves T V F where
  continuous : ContinuousOn (V []) (slab T)
  periodic : Periodic L T (V [])

namespace Forward
theorem compare (h : Forward L T V F) (j : Forward L T W G)
    (e : ∀ z ∈ slab T, F z ≤ G z) (z : Y) (x : z ∈ slab T) : V [] z ≤ W [] z := by
  apply sub_nonpos.mp
  apply maximum_principle (h.derivatives.sub j.derivatives) (h.continuous.sub j.continuous)
    (h.periodic.sub j.periodic) _ _ x
  · intro v
    simp only [Pi.sub_apply,h.initial v,j.initial v,sub_zero]
  intro y p
  rw [P_sub,Pi.sub_apply,h.equation p,j.equation p]
  exact sub_nonpos.mpr (e _ p)

theorem unique (h : Forward L T V F) (j : Forward L T W F) :
    EqOn (V []) (W []) (slab T) :=
  fun z p => le_antisymm (h.compare j (fun _ _ => le_rfl) z p)
    (j.compare h (fun _ _ => le_rfl) z p)

theorem add (h : Forward L T V F) (j : Forward L T W G) :
    Forward L T (V+W) (F+G) := by
  refine ⟨⟨h.derivatives.add j.derivatives,?_,?_⟩,
    h.continuous.add j.continuous,h.periodic.add j.periodic⟩
  · intro x
    simp only [Pi.add_apply,h.initial x,j.initial x,add_zero]
  intro z p
  rw [P_add,Pi.add_apply,h.equation p,j.equation p]; rfl
end Forward

end Ricci5.Kummer.AxisHeat
