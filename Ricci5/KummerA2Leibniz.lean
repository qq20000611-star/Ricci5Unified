import Ricci5.KummerA2Graded

/-! # Ordered Leibniz rule without any commutation assumption on the jets -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

/-- Process the innermost differentiation first. -/
def distribute (U V : Tower) : Word → Word → Word → Field
  | [], s,t => U s * V t
  | i::w,s,t => distribute U V w (i::s) t + distribute U V w s (i::t)

def product (u v : Family) : Family :=
  fun b w => distribute (u b) (v b) w.reverse [] []

variable {u v : Family} {b : ℝ}

theorem distribute_deriv (a : Coherent u) (c : Coherent v) (d : 0 < b)
    (i : Dir) (w s t : Word) :
    Along i (distribute (u b) (v b) w s t) (distribute (u b) (v b) (w++[i]) s t) := by
  induction w generalizing s t with
  | nil =>
    intro z
    have j := (a b d s i z).mul (c b d t i z)
    simpa only [line_zero,distribute,Pi.mul_apply,Pi.add_apply,List.nil_append] using! j
  | cons j w ih =>
    rw [List.cons_append,distribute,distribute]
    exact fun z => (ih (j::s) t z).add (ih s (j::t) z)

theorem Coherent.product (a : Coherent u) (c : Coherent v) :
    Coherent (AxisHeat.product u v) := by
  intro b d w i
  rw [AxisHeat.product,AxisHeat.product,List.reverse_cons]
  exact distribute_deriv a c d i _ _ _

theorem Coherent.sub (a : Coherent u) (c : Coherent v) : Coherent (u-v) :=
  fun b d w i z => (a b d w i z).sub (c b d w i z)

theorem distribute_zero {U V : Tower} {z : Y} (v₀ : ∀ w, V w z = 0)
    (w s t : Word) : distribute U V w s t z = 0 := by
  induction w generalizing s t with
  | nil => simp [distribute,v₀]
  | cons i w ih => simp [distribute,ih]

theorem product_zero {z : Y} (v₀ : ∀ w, v b w z = 0) (u : Family) (w : Word) :
    product u v b w z = 0 := distribute_zero v₀ _ _ _

end Ricci5.Kummer.AxisHeat
