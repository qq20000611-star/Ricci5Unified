import Ricci5.KummerA5Fine

/-! # From higher pointwise bounds to the full scaled norm on a rectangle -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {V W : Chain} {D : Set Point} {α r q M h : ℝ} {f g k : Fn}

theorem tick_step (d : 0 < r) (m : 0 ≤ M) (l : AxisHeat.Fraction α)
    (s : Rect p D) (a : Temporal p f g) (i : Bdd D f (M * r^q))
    (t : Bdd D g (M * r^(q-2))) : Tick D f α (2*M * r^(q-1-α)) := by
  intro u x y z h v b e
  rw [sub_sub]
  rcases le_total h r with j|j
  · have q₁ := s.time x z a t
    rw [e,Prod.mk.eta] at q₁
    apply (q₁.trans (mul_le_mul_of_nonneg_left b (by positivity))).trans
    have w := exchange_power v d m j l.two.le q
    rw [Real.rpow_two] at w
    exact w.trans (by gcongr; linarith)
  apply ((abs_sub _ _).trans (add_le_add (i _ z) (i _ x))).trans
  rw [←two_mul,←mul_assoc]
  calc
    _ = 2*M*r^(q-(1+α))*r^(1+α) := by rw [mul_assoc (2*M),←Real.rpow_add d,sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow d.le j l.next.le) (by positivity)

theorem osc_step (d : 0 < r) (m : 0 ≤ M) (l : AxisHeat.Fraction α)
    (s : Rect p D) (x₁ : Spatial p f k) (a : Temporal p f g) (i : Bdd D f (M * r^q))
    (b : Bdd D k (M * r^(q-1))) (t : Bdd D g (M * r^(q-2))) :
    Osc D f α (2*M * r^(q-α)) := by
  apply osc_from_short d m l.pos.le i
  intro u x y z h v g₁ l₁
  have e := s.time x z a t
  have e' := s.space x z x₁ b
  have u₁ := exchange_power v d m g₁ l.lt.le q
  have u₂ := exchange_power v d m g₁ (by linarith [l.lt] : α ≤ 2) q
  rw [Real.rpow_one] at u₁
  rw [Real.rpow_two] at u₂
  apply (abs_sub_le _ (f (u.1,y.2)) _).trans
  have h₁ := e'.trans ((mul_le_mul_of_nonneg_left l₁.space (by positivity)).trans u₁)
  have h₂ := e.trans ((mul_le_mul_of_nonneg_left l₁.time (by positivity)).trans u₂)
  linarith only [h₁,h₂]

theorem partial_of_smooth (d : 0 < r) (m : 0 ≤ M) (s : Rect p D)
    (x : Spatial p (V 2) (V 3)) (t : ∀ j : ℕ, j = 1 ∨ j = 2 → Temporal p (V j) (W j))
    (u : ∀ j : ℕ, j ≤ 3 → Bdd D (V j) (M*r^(q-j)))
    (v : ∀ j : ℕ, j = 1 ∨ j = 2 → Bdd D (W j) (M*r^(q-(j:ℝ)-2))) :
    Partial D V p.α q r (2*M) := by
  constructor
  · exact fun j l => (u j (by omega)).mono (by gcongr; linarith)
  · apply osc_step d m p.holder s x (t 2 (.inr rfl))
    · simpa using u 2 (by decide)
    · rw [show q-2-1 = q-(3:ℕ) by push_cast; ring]; exact u 3 le_rfl
    · simpa using v 2 (.inr rfl)
  have b := tick_step (q:=q-1) d m p.holder s (t 1 (.inl rfl))
    (by simpa using u 1 (by decide)) (by simpa using v 1 (.inl rfl))
  rwa [show q-1-1 = q-2 by ring] at b

end Ricci5.Kummer.Terminal
