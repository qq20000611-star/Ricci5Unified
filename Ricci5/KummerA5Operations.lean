import Ricci5.KummerA5Norms

/-! # Linear operations on the estimates and on the actual derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {D : Set Point} {f g : Fn} {U V : Jet} {α q r M N a : ℝ} {p : Params}

theorem Bdd.add (u₁ : Bdd D f M) (u₂ : Bdd D g N) :
    Bdd D (f+g) (M+N) := by
  intro u x
  exact (abs_add_le _ _).trans (add_le_add (u₁ u x) (u₂ u x))
theorem Bdd.sub (u₁ : Bdd D f M) (u₂ : Bdd D g N) :
    Bdd D (f-g) (M+N) := by
  intro u x
  exact (abs_sub _ _).trans (add_le_add (u₁ u x) (u₂ u x))
theorem Bdd.smul (u₁ : Bdd D f M) (a : ℝ) : Bdd D (a • f) (|a| * M) := by
  intro u x
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (u₁ u x) (abs_nonneg _)
theorem Bdd.zero (D : Set Point) : Bdd D 0 0 := by
  intro u x; simp

theorem Osc.add (u₁ : Osc D f α M) (u₂ : Osc D g α N) :
    Osc D (f+g) α (M+N) := by
  intro _ x _ y _ d h
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (u₁ x y d h) (u₂ x y d h))
theorem Osc.sub (u₁ : Osc D f α M) (u₂ : Osc D g α N) :
    Osc D (f-g) α (M+N) := by
  intro _ x _ y _ d h
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (u₁ x y d h) (u₂ x y d h))
theorem Osc.smul (u₁ : Osc D f α M) (a : ℝ) : Osc D (a • f) α (|a| * M) := by
  intro _ x _ y _ d h
  simp only [Pi.smul_apply,smul_eq_mul,←mul_sub,mul_assoc,abs_mul]
  exact mul_le_mul_of_nonneg_left (u₁ x y d h) (abs_nonneg _)
theorem Osc.zero (D : Set Point) (α : ℝ) : Osc D 0 α 0 := by
  intro _ x _ y _ d h; simp

theorem Tick.add (u₁ : Tick D f α M) (u₂ : Tick D g α N) :
    Tick D (f+g) α (M+N) := by
  intro _ x _ y _ d h k
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (u₁ x y d h k) (u₂ x y d h k))
theorem Tick.sub (u₁ : Tick D f α M) (u₂ : Tick D g α N) :
    Tick D (f-g) α (M+N) := by
  intro _ x _ y _ d h k
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (u₁ x y d h k) (u₂ x y d h k))
theorem Tick.smul (u₁ : Tick D f α M) (a : ℝ) : Tick D (a • f) α (|a| * M) := by
  intro _ x _ y _ d h k
  simp only [Pi.smul_apply,smul_eq_mul,←mul_sub,mul_assoc,abs_mul]
  exact mul_le_mul_of_nonneg_left (u₁ x y d h k) (abs_nonneg _)
theorem Tick.zero (D : Set Point) (α : ℝ) : Tick D 0 α 0 := by
  intro _ x _ y _ d h k; simp

theorem Full.add (b : Full D U α q r M) (c : Full D V α q r N) :
    Full D (U+V) α q r (M+N) := by
  constructor
  · intro i; rw [add_mul]; exact (b.sup i).add (c.sup i)
  · rw [add_mul]; exact (b.hess).add (c.hess)
  · rw [add_mul]; exact (b.rate).add (c.rate)
  · rw [add_mul]; exact (b.tick).add (c.tick)
theorem Full.sub (b : Full D U α q r M) (c : Full D V α q r N) :
    Full D (U-V) α q r (M+N) := by
  constructor
  · intro i; rw [add_mul]; exact (b.sup i).sub (c.sup i)
  · rw [add_mul]; exact (b.hess).sub (c.hess)
  · rw [add_mul]; exact (b.rate).sub (c.rate)
  · rw [add_mul]; exact (b.tick).sub (c.tick)
theorem Full.smul (b : Full D U α q r M) (a : ℝ) :
    Full D (a • U) α q r (|a| * M) := by
  constructor
  · intro i; rw [mul_assoc]; exact (b.sup i).smul a
  · rw [mul_assoc]; exact (b.hess).smul a
  · rw [mul_assoc]; exact (b.rate).smul a
  · rw [mul_assoc]; exact (b.tick).smul a
theorem Full.zero (D : Set Point) (α q r : ℝ) : Full D 0 α q r 0 := by
  constructor
  · intro i; rw [zero_mul]; exact Bdd.zero D
  · rw [zero_mul]; exact Osc.zero D α
  · rw [zero_mul]; exact Osc.zero D α
  · rw [zero_mul]; exact Tick.zero D α

theorem Source.add (b : Source D f α q r M) (c : Source D g α q r N) :
    Source D (f+g) α q r (M+N) := by
  constructor
  · rw [add_mul]; exact (b.sup).add (c.sup)
  · rw [add_mul]; exact (b.osc).add (c.osc)
theorem Source.sub (b : Source D f α q r M) (c : Source D g α q r N) :
    Source D (f-g) α q r (M+N) := by
  constructor
  · rw [add_mul]; exact (b.sup).sub (c.sup)
  · rw [add_mul]; exact (b.osc).sub (c.osc)
theorem Source.smul (b : Source D f α q r M) (a : ℝ) :
    Source D (a • f) α q r (|a| * M) := by
  constructor
  · rw [mul_assoc]; exact (b.sup).smul a
  · rw [mul_assoc]; exact (b.osc).smul a
theorem Source.zero (D : Set Point) (α q r : ℝ) : Source D 0 α q r 0 := by
  constructor
  · rw [zero_mul]; exact Bdd.zero D
  · rw [zero_mul]; exact Osc.zero D α

theorem Classical.add (h : Classical p U) (g : Classical p V) : Classical p (U+V) :=
  ⟨fun t u x => (h.space t u x).add (g.space t u x),
    fun t u x => (h.second t u x).add (g.second t u x),
    fun x t u => (h.time x t u).add (g.time x t u)⟩
theorem Classical.sub (h : Classical p U) (g : Classical p V) : Classical p (U-V) :=
  ⟨fun t u x => (h.space t u x).sub (g.space t u x),
    fun t u x => (h.second t u x).sub (g.second t u x),
    fun x t u => (h.time x t u).sub (g.time x t u)⟩
theorem Classical.smul (h : Classical p U) (a : ℝ) : Classical p (a • U) :=
  ⟨fun t u x => (h.space t u x).const_mul a,
    fun t u x => (h.second t u x).const_mul a,
    fun x t u => (h.time x t u).const_mul a⟩
theorem Classical.zero (p : Params) : Classical p 0 :=
  ⟨fun _ _ _ => hasDerivAt_const _ _,fun _ _ _ => hasDerivAt_const _ _,
    fun _ _ _ => (hasDerivAt_const _ _).hasDerivWithinAt⟩

end Ricci5.Kummer.Terminal
