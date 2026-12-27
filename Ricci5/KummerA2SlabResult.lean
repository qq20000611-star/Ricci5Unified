import Ricci5.KummerA2ActualTime

/-! # The original-time statement and its full trace certificate in elapsed time -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

/-- `A,U,W` are expressed in the original clock. The detailed trace,
uniqueness and correction conclusions in `elapsed` use elapsed time. -/
structure Exterior (L : Cover) (τ T B a θ C N M : ℝ) (c : Parity) (F H : Field)
    (A U W : Tower) : Prop where
  elapsed : Split L (T-τ) B a θ C N M c (clock τ F) (clock τ H)
    (reset τ A) (reset τ U) (reset τ W)
  solution : EquationFrom τ T ((A+W)+(U-W)) (F+H)
  regular : ClassicalOn (Icc τ T) (slabFrom τ T) (A+W) 3 a (C*(N+M))
  initial : ∀ x : E, (A+W) [] (τ,x) = 0
  tail : EquationFrom τ T (U-W) (H-P W)
  scaled : ∀ z : Y, 0 < L.radius.ρ z.2 →
    Scaled (boxFrom τ T z (L.radius.ρ z.2 / 8)) (U-W) 2 a (3+θ) (L.radius.ρ z.2) (C*M)
  evenOdd : Component L c (A+W) ∧ Component L c (U-W)

variable {L : Cover} {τ T B a θ C N M : ℝ} {c : Parity} {F H : Field} {A U W : Tower}

theorem Split.actual
    (h : Split L (T-τ) B a θ C N M c (clock τ F) (clock τ H) A U W) :
    Exterior L τ T B a θ C N M c F H (reset (-τ) A) (reset (-τ) U) (reset (-τ) W) := by
  constructor
  · simpa only [reset_inv] using h
  · have v : Solves (T-τ) ((A+W)+(U-W)) (clock τ (F+H)) := h.forward.toSolves
    simpa only [reset_add,reset_sub] using v.actual
  · simpa only [reset_add] using par_actual h.regular
  · intro x
    change (A+W) [] (τ + -τ,x) = _
    rw [add_neg_cancel,h.initial]
  · have e : Solves (T-τ) (U-W) (clock τ (H-P (reset (-τ) W))) := by
      rw [P_reset]
      have q : clock τ (clock (-τ) (P W)) = P W := by
        funext z; simp [clock]
      rw [show clock τ (H-clock (-τ) (P W)) =
        clock τ H - clock τ (clock (-τ) (P W)) by rfl,q]
      exact h.roughHeat.corrected.toSolves
    exact e.actual
  · intro z p
    exact actual_scale (L:=L) (τ:=τ) (T:=T) (z:=z)
      (h.roughHeat.scaled (shift (-τ) z) p)
  exact ⟨h.regularSymmetry.reset _,h.tailSymmetry.reset _⟩

end Ricci5.Kummer.AxisHeat
