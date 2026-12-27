import Ricci5.KummerA5ClassicalHeat

/-! # Parabolic order from the vanishing spatial jet by a two-step descent -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def Vanish (p : Params) (c : ℝ) (V : Chain) (n : ℕ) :=
  ∀ i < n, V i (event p c) = 0

def OrderBound (p : Params) (c : ℝ) (V : Chain) (n j : ℕ) (M : ℝ) :=
  ∀ ⦃r : ℝ⦄, 0 < r → r ≤ 2 →
    Bdd (patch p c r) (V j) (M*r^((n:ℝ)-j))

variable {p : Params} {V : Chain} {c M : ℝ} {n j : ℕ}

theorem SmoothHeat.order_bound (a : SmoothHeat p V) (h : Vanish p c V n) (l : j ≤ n+1) :
    ∃ M : ℝ, 0 < M ∧ OrderBound p c V n j M := by
  obtain ⟨C,v,k⟩ := a.box_bound c 2 (n+1)
  suffices ∀ i : ℕ, ∀ t ≤ n+1, n-t = i → ∃ M, 0 < M ∧ OrderBound p c V n t M from
    this _ j l rfl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro t u s
    by_cases m : n ≤ t
    · refine ⟨2*C,by positivity,fun r d w x e => (k t u x (e.inc w)).trans ?_⟩
      rcases show t = n ∨ t = n+1 by omega with z|z
      · rw [z,sub_self,Real.rpow_zero,mul_one]; linarith
      rw [z,Nat.cast_succ,show (n:ℝ)-(n+1) = -1 by ring,Real.rpow_neg_one,←div_eq_mul_inv]
      exact (le_div_iff₀ d).mpr (by nlinarith)
    obtain ⟨A,y,b⟩ := ih (n-(t+1)) (by omega) (t+1) (by omega) rfl
    obtain ⟨B,z,g⟩ := ih (n-(t+2)) (by omega) (t+2) (by omega) rfl
    have e := p.speed
    refine ⟨0+A+p.a*B,by positivity,fun r d w => ?_⟩
    apply descend_step d y.le (mul_pos e z).le _ (a.dx t) (a.dt t) (L:=0)
    · rw [h t (by omega),abs_zero,zero_mul]
    · simpa only [Nat.cast_succ,sub_add_eq_sub_sub] using b d w
    have o := (g d w).smul p.a
    rw [abs_of_pos p.speed,←mul_assoc,Nat.cast_add,Nat.cast_ofNat,sub_add_eq_sub_sub] at o
    exact o

theorem SmoothHeat.orders (a : SmoothHeat p V) (h : Vanish p c V n) :
    ∃ M : ℝ, 0 < M ∧ ∀ j ≤ n+1, OrderBound p c V n j M := by
  choose A _ t using fun i : Fin (n+2) => a.order_bound (j:=i) h (by omega)
  obtain ⟨C,d,q⟩ := collect_cost A
  refine ⟨C,d,fun j l r x w => ?_⟩
  let i : Fin (n+2) := ⟨j,by omega⟩
  exact (t i x w).mono (mul_le_mul_of_nonneg_right (q i) (by positivity))

theorem SmoothHeat.full_orders (a : SmoothHeat p V) (h : Vanish p c V n) (l : 3 ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ⦃r : ℝ⦄, 0 < r → r ≤ 2 →
      Full (patch p c r) (bundle p V) p.α n r M := by
  obtain ⟨A,d,b⟩ := a.orders h
  exact ⟨_,fullPrice_nn p d.le,fun _ x y => a.full x d.le (rect_patch _ _ _)
    (fun j z => b _ (by omega) x y)⟩

theorem SmoothHeat.local_order (a : SmoothHeat p V) (h : Vanish p c V n) (l : 3 ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ LocalU p c (bundle p V) n M := by
  obtain ⟨M,d,t⟩ := a.full_orders h l
  exact ⟨M*2^(n:ℝ),by positivity,local_of_boxes d t⟩

end Ricci5.Kummer.Terminal
