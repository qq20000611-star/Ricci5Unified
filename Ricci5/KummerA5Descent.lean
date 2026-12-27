import Ricci5.KummerA5Coarse

/-! # Descend two parabolic orders at a time without assuming nearby high derivatives of the full solution -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def drift (p : Params) (f : Fn) (V : Chain) (n j : ℕ) : Fn :=
  p.a • old p f V n (j+2) + rim p f (level p n) j

def Spatial (p : Params) (f g : Fn) :=
  ∀ t ∈ p.I, ∀ x, HasDerivAt (fun y => f (t,y)) (g (t,x)) x
def Temporal (p : Params) (f g : Fn) :=
  ∀ x, ∀ t ∈ p.I, HasDerivWithinAt (fun s => f (s,x)) (g (t,x)) p.I t

variable {p : Params} {c ε r M A B L : ℝ} {f g v : Fn} {V : Chain} {j n : ℕ}

theorem Matched.dx (a : Matched p c ε f V M) (n j : ℕ) :
    Spatial p (old p f V n j) (old p f V n (j+1)) := fun _ _ _ =>
  (a.input.temp.past_space _ _ _ _).add (a.homogeneous.space _ _ _)

theorem Matched.dt (a : Matched p c ε f V M) (n j : ℕ) :
    Temporal p (old p f V n j) (drift p f V n j) := by
  intro x t s
  refine ((a.input.temp.past_time n j x s).add (a.homogeneous.time j t x)).hasDerivWithinAt
    |>.congr_deriv ?_
  simp only [old,drift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,level]
  ring

theorem Matched.drift_bound (a : Matched p c ε f V M) (l : j ≤ p.k+2)
    (g : Bdd (patch p c (level p n)) (old p f V n (j+2))
      (B*M*level p n ^ exponent p (j+2))) :
    Bdd (patch p c (level p n)) (drift p f V n j)
      ((p.a*B+expense p c ε)*M*level p n ^ exponent p (j+2)) := by
  have v : Bdd (patch p c (level p n)) (rim p f (level p n) j)
      (expense p c ε*M*level p n ^ exponent p (j+2)) :=
    fun _ s => a.input.rim_bound (level_pos p _) (level_le p _) s l
  apply ((g.smul p.a).add v).mono
  rw [abs_of_pos p.speed]; exact le_of_eq (by ring)

theorem descend_step (d : 0 < r) (k : 0 ≤ A) (l : 0 ≤ B) (q : ℝ)
    (x : Spatial p f g) (t : Temporal p f v) (w : |f (event p c)| ≤ L*r^q)
    (j : Bdd (patch p c r) g (A * r^(q-1))) (s : Bdd (patch p c r) v (B * r^(q-2))) :
    Bdd (patch p c r) f ((L+A+B)*r^q) := by
  intro y b
  have a := rect_patch p c r
  have e : event p c ∈ patch p c r := Box.event _ _ d.le
  have m := a.space e b x j
  have n := a.time e b t s
  have h := b.space
  have i := b.time
  have v₁ := abs_add_le (f y-f (event p c)) (f (event p c))
  rw [sub_add_cancel] at v₁
  apply v₁.trans
  · apply le_trans (add_le_add ((abs_sub_le _ (f (p.T,y.2)) _).trans (add_le_add
      (n.trans (mul_le_mul_of_nonneg_left i (by positivity)))
      (m.trans (mul_le_mul_of_nonneg_left h (by positivity))))) w)
    have i₁ : r^(q-1) * r = r^q := by rw [Real.rpow_sub d,Real.rpow_one,div_mul_cancel₀ _ d.ne']
    have i₂ : r^(q-2) * r^2 = r^q := by
      rw [Real.rpow_sub d,Real.rpow_two,div_mul_cancel₀ _ (by positivity)]
    rw [mul_assoc B,mul_assoc A,i₁,i₂]
    exact le_of_eq (by ring)

end Ricci5.Kummer.Terminal
