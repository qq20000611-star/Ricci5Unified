import Ricci5.KummerA2SmoothSource

/-! # The two orders of the mixed space-time derivative agree at both endpoints -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def regularJet (B : ℝ) (F : Field) (G : Ix → Field) : Tower
  | [some i,none] => velocity B (G i)
  | [none,some i] => velocity B (G i)
  | w => roughJet B F w

variable {T a M B : ℝ} {F : Field} {G : Ix → Field} {w : Word}

theorem regular_two (B F G) (e : degree w ≤ 2) :
    regularJet B F G w = roughJet B F w := by
  unfold regularJet
  split <;> first | rfl | simp [cost] at e

theorem regular_dt (B F G) : regularJet B F G dt = velocity B F := rough_dt B F
theorem regular_empty (B F G) : regularJet B F G [] = potential B F [] := rough_empty B F
theorem regular_P (B F G) : P (regularJet B F G) = F := rough_P B F

private theorem mixed_last (B F G) (i : Ix) (w : Word) (j : w ≠ dt) :
    regularJet B F G (w++[some i]) = potential B F (w++[some i]) := by
  have h : HasSpace (w++[some i]) := ⟨i,by simp⟩
  rw [←rough_space B F h]
  unfold regularJet
  split
  · rename_i k p
    have c := congrArg List.getLast? p
    simp at c
  · rename_i k p
    have c := congrArg List.dropLast p
    simp at c
    exact False.elim (j c)
  · rfl

theorem Refined.last (f : Refined T a M F G) (d : 0 < B) (i : Ix) (w : Word) :
    regularJet B F G (w++[some i]) = roughJet B (G i) w := by
  by_cases j : w = dt
  · subst w; exact (rough_dt _ _).symm
  rw [mixed_last _ _ _ _ _ j,f.inner d,roughJet,ite_eq_right j]

theorem regular_mixed (B F G) (i : Ix) :
    regularJet B F G [some i,none] = regularJet B F G [none,some i] := rfl

end Ricci5.Kummer.AxisHeat
