import Ricci5.KummerA2Pairs

/-! # Componentwise parabolic norms with separate scales for each order -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def Bdd (D : Set Y) (F : Field) (M : ℝ) :=
  ∀ z ∈ D, |F z| ≤ M

def Osc (D : Set Y) (F : Field) (p M : ℝ) :=
  ∀ ⦃z⦄, z ∈ D → ∀ ⦃y⦄, y ∈ D → ∀ ⦃h⦄, 0 < h → Near z y h → |F y-F z| ≤ M * h^p

def Tick (D : Set Y) (F : Field) (p M : ℝ) :=
  ∀ ⦃z⦄, z ∈ D → ∀ ⦃y⦄, y ∈ D → ∀ ⦃h⦄, 0 < h → Near z y h → y.2 = z.2 →
    |F y-F z| ≤ M * h^p

structure Estimate (D : Set Y) (V : Tower) (k : ℕ) (a : ℝ) (A : ℕ → ℝ) (H : ℝ) : Prop where
  sup : ∀ w, degree w ≤ k → Bdd D (V w) (A (degree w))
  top : ∀ w, degree w = k → Osc D (V w) a H
  time : ∀ w, degree w + 1 = k → Tick D (V w) (1+a) H

abbrev Whole (D : Set Y) (V : Tower) (k : ℕ) (a M : ℝ) :=
  Estimate D V k a (fun _ => M) M

/-- The `r`-rescaled norm is bounded by `M * r^q`. -/
abbrev Scaled (D : Set Y) (V : Tower) (k : ℕ) (a q r M : ℝ) :=
  Estimate D V k a (fun l => M * r^(q-l)) (M * r^(q-k-a))

variable {D D' : Set Y} {F G : Field} {p M N : ℝ}

theorem Bdd.mono (h : Bdd D F M) (e : M ≤ N) : Bdd D F N :=
  fun z j => (h z j).trans e
theorem Osc.mono (h : Osc D F p M) (e : M ≤ N) : Osc D F p N :=
  fun _ x _ y _ r t => (h x y r t).trans (mul_le_mul_of_nonneg_right e (by positivity))
theorem Tick.mono (h : Tick D F p M) (e : M ≤ N) : Tick D F p N :=
  fun _ x _ y _ r t v => (h x y r t v).trans (mul_le_mul_of_nonneg_right e (by positivity))

theorem Bdd.restrict (h : Bdd D F M) (e : D' ⊆ D) : Bdd D' F M :=
  fun z j => h z (e j)
theorem Osc.restrict (h : Osc D F p M) (e : D' ⊆ D) : Osc D' F p M :=
  fun _ x _ y => h (e x) (e y)
theorem Tick.restrict (h : Tick D F p M) (e : D' ⊆ D) : Tick D' F p M :=
  fun _ x _ y => h (e x) (e y)

theorem Osc.time (h : Osc D F p M) : Tick D F p M :=
  fun _ x _ y _ r t _ => h x y r t
theorem Bdd.add (h : Bdd D F M) (j : Bdd D G N) : Bdd D (F+G) (M+N) :=
  fun z x => (abs_add_le _ _).trans (add_le_add (h z x) (j z x))
theorem Bdd.sub (h : Bdd D F M) (j : Bdd D G N) : Bdd D (F-G) (M+N) :=
  fun z x => (abs_sub _ _).trans (add_le_add (h z x) (j z x))

theorem Osc.add (h : Osc D F p M) (j : Osc D G p N) : Osc D (F+G) p (M+N) := by
  intro z x w y u r t
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h x y r t) (j x y r t))

theorem Osc.sub (h : Osc D F p M) (j : Osc D G p N) : Osc D (F-G) p (M+N) := by
  intro z x w y u r t
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h x y r t) (j x y r t))

theorem Tick.add (h : Tick D F p M) (j : Tick D G p N) : Tick D (F+G) p (M+N) := by
  intro z x w y u r t v
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h x y r t v) (j x y r t v))

theorem Tick.sub (h : Tick D F p M) (j : Tick D G p N) : Tick D (F-G) p (M+N) := by
  intro z x w y u r t v
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h x y r t v) (j x y r t v))

end Ricci5.Kummer.AxisHeat
