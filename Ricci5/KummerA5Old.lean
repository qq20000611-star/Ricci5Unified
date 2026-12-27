import Ricci5.KummerA5Smooth

/-! # Complete control of the old-time part after terminal compensation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {c M : ℝ} {f : Fn} {V : Chain}

theorem uniform_old (p : Params) (c ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f V M⦄, Matched p c ε f V M → ∀ n j, j ≤ 4 →
    Bdd (patch p c (level p n)) (old p f V n j) (C*M*(level p n)^exponent p j) := by
  have e (i : Fin 5) : Coarse p c ε i.val :=
    coarse_all p c ε _ (by have := p.k_ge; omega)
  unfold Coarse at e
  choose A a h using e
  obtain ⟨C,m,l⟩ := collect_cost A
  refine ⟨C,m,?_⟩
  intro f V M g n j t
  exact (h ⟨j,by omega⟩ g n).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (l _) g.input.nn) (Real.rpow_nonneg (level_pos _ _).le _))

theorem old_cost (p : Params) (c ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f V M⦄, Matched p c ε f V M → ∀ n,
    Partial (patch p c (level p n)) (old p f V n) p.α p.w (level p n) (C*M) := by
  obtain ⟨A,m,z⟩ := uniform_old p c ε
  let B := p.a*A+expense p c ε
  have i : 0 < B := add_pos (mul_pos p.speed m) (expense_pos _ _ _)
  refine ⟨2*(A+B),by positivity,?_⟩
  intro f V M a n
  have d := level_pos p n
  have l := a.input.nn
  rw [mul_assoc]
  apply partial_of_smooth (W:=drift p f V n) d (by positivity)
    (rect_patch p c _) (a.dx n 2) (fun j _ => a.dt n j)
  · intro j h
    exact (z a n j (by omega)).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right i.le) l) (by positivity))
  intro j h
  have w := a.drift_bound (j:=j) (by omega) (z a n (j+2) (by omega))
  rw [show exponent p (j+2) = p.w-j-2 by unfold exponent; push_cast; ring] at w
  exact w.mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left m.le) l) (by positivity))

def bundle (p : Params) (V : Chain) : Jet
  | .v => V 0
  | .z => V 1
  | .zz => V 2
  | .t => p.a • V 2

theorem heat_bundle (p : Params) (V : Chain) : heat p (bundle p V) = 0 := by
  funext u; simp [heat,bundle]

theorem Caloric.classical (h : Caloric p V) : Classical p (bundle p V) :=
  ⟨fun _ _ _ => h.space 0 _ _,fun _ _ _ => h.space 1 _ _,
    fun _ _ _ => (h.time 0 _ _).hasDerivWithinAt⟩

def tuned (p : Params) (f : Fn) (V : Chain) := duhamel p f + bundle p V

theorem heat_tuned (h : AxisHeat.Data (lifted p f)) (V : Chain) :
    EqOn (heat p (tuned p f V)) f p.strip := by
  rw [tuned,heat_add,heat_bundle,add_zero]; exact duhamel_solves h

theorem tuned_chain (p : Params) (f : Fn) (V : Chain) (j : ℕ) (q : j ≤ 2) :
    chain (tuned p f V) j = (flow p f + V) j := by interval_cases j <;> rfl

end Ricci5.Kummer.Terminal
