import Ricci5.KummerA2OrderRate

/-! # A dyadic synthesis theorem for full parabolic jets, also across the initial plane -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def Graded (u : Family) (k : ℕ) (a C : ℝ) : Prop :=
  ∀ w, degree w ≤ k+2 → Rate u w (orders k a w) C

variable {B a C : ℝ} {u : Family} {k : ℕ} {w : Word} {i : Dir}

theorem cost_two (i : Dir) : cost i ≤ 2 := by cases i <;> simp [cost]
theorem cost_one (i : Dir) : 1 ≤ cost i := by cases i <;> simp [cost]

namespace Graded
variable (h : Graded u k a C) (d : 0 < B) (p : Fraction a)
include h d p

theorem sum (j : degree w ≤ k) : Converges B u w :=
  (h w (by omega)).sum d (p.order j)

theorem along (v : Coherent u) (j : degree (i::w) ≤ k) :
    Along i (total B u w) (total B u (i::w)) := by
  have s : degree w ≤ k := (Nat.le_add_left _ _).trans j
  exact series_along d v (h.sum d p s) (h _ (by omega)) (p.order j)

theorem regular (v : Coherent u) (c : 0 ≤ C) :
    ClassicalOn univ univ (total B u) k a (fullCost B k a*C) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro w j i t _
    exact (h.along (i:=some i) d p v (by rw [degree_cons,cost]; omega)).spatial t
  · intro w j
    exact (h.along (i:=none) d p v (by rw [degree_cons,cost]; omega)).temporalOn _
  · exact fun w j => p.bound d c j (h w (by omega))
  · intro w j
    apply p.osc d c v j (h w (by omega))
    intro i
    exact h _ (by rw [degree_cons]; have := cost_two i; omega)
  · intro w j
    exact p.clock d c v j (h w (by omega)) (h _ (by rw [degree_cons,cost]; omega))
end Graded

end Ricci5.Kummer.AxisHeat
