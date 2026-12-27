import Ricci5.KummerA2Origin
import Ricci5.KummerA2Assemble

/-! # Recovering the equations and derivatives in the original time coordinate -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

structure EquationFrom (τ T : ℝ) (V : Tower) (F : Field) : Prop where
  jets : Jets (Icc τ T) V 2
  initial : ∀ x : E, V [] (τ,x) = 0
  equation : EqOn (P V) F (slabFrom τ T)

variable {τ T a M : ℝ} {F : Field} {V : Tower} {k : ℕ} {L : Cover} {c : Parity}

@[simp] theorem clock_inv (τ : ℝ) (F : Field) : clock (-τ) (clock τ F) = F := by
  funext z
  simp only [clock,Function.comp_apply,shift_inv]

theorem P_reset (τ : ℝ) (V : Tower) : P (reset τ V) = clock τ (P V) := rfl

theorem Solves.actual (h : Solves (T-τ) V (clock τ F)) :
    EquationFrom τ T (reset (-τ) V) F := by
  refine ⟨h.derivatives.reset elapsed,?_,?_⟩
  · intro x; simp [reset,clock,shift,h.initial x]
  intro z p
  change P V (shift (-τ) z) = _
  rw [h.equation (elapsed_slab p),clock,Function.comp_apply,shift_inv]

theorem par_actual (h : Par (T-τ) V k a M) :
    ClassicalOn (Icc τ T) (slabFrom τ T) (reset (-τ) V) k a M :=
  ⟨h.jets.reset elapsed,h.estimates.reset elapsed_slab⟩

theorem Component.reset (h : Component L c V) (τ : ℝ) : Component L c (AxisHeat.reset τ V) :=
  ⟨fun v p w z => h.period v p w (shift τ z),fun w z => h.parity w (shift τ z)⟩

theorem actual_scale {q : ℝ} {z : Y} {h : ℝ}
    (v : Scaled (box (T-τ) (shift (-τ) z) h) V k a q (L.radius.ρ z.2) M) :
    Scaled (boxFrom τ T z h) (reset (-τ) V) k a q (L.radius.ρ z.2) M :=
  v.reset elapsed_box

end Ricci5.Kummer.AxisHeat
