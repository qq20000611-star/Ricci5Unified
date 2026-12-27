import Ricci5.KummerA2SlabResult
import Ricci5.KummerA2UnitCover

/-! # A2. Flat exterior heat with axis-jet reconstruction -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

/-- The initial time is arbitrary. Input norms are written using `t-τ`.
The constant is chosen before either source or the component parity.
The tower `A` is the heat solution of the regular input, `U` is the
heat solution of the rough input, and `W` is a Whitney reconstruction.
The output split is `(A+W)+(U-W)`. -/
theorem a2 (L : Cover) (s : Collar) {τ T α β : ℝ}
    (t : τ ≤ T) (a : 0 < α) (b : 0 < β) (u : α+β < 1) :
    ∃ B C : ℝ, 0 < B ∧ T-τ ≤ B^2 ∧ 0 < C ∧
      ∀ (c : Parity) (F H : Field) (G : Ix → Field) (N M : ℝ),
        Regular (T-τ) α N (clock τ F) (fun i => clock τ (G i)) →
        Tail L.radius s (T-τ) α (α+β) M (clock τ H) →
        Lift L (T-τ) c (clock τ F) → Lift L (T-τ) c (clock τ H) →
        ∃ A U W : Tower, Exterior L τ T B α (α+β) C N M c F H A U W := by
  let B := T-τ+1
  have d : 0 < B := by unfold B; linarith
  have k : T-τ ≤ B^2 := by unfold B; nlinarith [sq_nonneg (T-τ)]
  have j := prices L.radius s d (show Gap α (α+β) from ⟨a,by linarith,u⟩)
  refine ⟨B,_,d,k,j.pos,?_⟩
  intro c F H G N M f h p q
  exact ⟨_,_,_,(assemble d k j f h p q).actual⟩

end Ricci5.Kummer.AxisHeat
