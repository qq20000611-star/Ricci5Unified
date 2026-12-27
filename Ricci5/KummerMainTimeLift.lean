import Ricci5.KummerMainLeading

/-! # Multiplication of a caloric polynomial by the signed terminal time lag -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Drift
variable {p : Params} {b : Pattern} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi}
  {c q r t M N : ℝ} {U V : Jet} {u v : Point}

def lag (p : Params) (H : Chain) : Chain := fun j u => (u.1-p.T)*H j u
def change (p : Params) (H : Chain) : Chain := fun j => H j + p.a • lag p H (j+2)
def liftTime (p : Params) (H : Chain) : Jet
  | .v => lag p H 0
  | .z => lag p H 1
  | .zz => lag p H 2
  | .t => change p H 0

variable {H : Chain} {D : Set Point}

theorem lag_dx (a : Caloric p H) (j : ℕ) : Spatial p (lag p H j) (lag p H (j+1)) :=
  fun t _ x => (a.space j t x).const_mul (t-p.T)

theorem lag_dt (a : Caloric p H) (j : ℕ) : Temporal p (lag p H j) (change p H j) := by
  intro x t _
  refine (((hasDerivAt_id' t).sub_const p.T).mul (a.time j t x)).hasDerivWithinAt.congr_deriv ?_
  simp only [change,Pi.add_apply,Pi.smul_apply,smul_eq_mul,lag]
  ring

theorem lift_classical (a : Caloric p H) : Terminal.Classical p (liftTime p H) :=
  ⟨lag_dx a 0,lag_dx a 1,lag_dt a 0⟩

theorem lift_heat (p : Params) (H : Chain) : heat p (liftTime p H) = H 0 := by
  funext u
  simp [heat,liftTime,change]

theorem lag_bound {j : ℕ} (d : 0 < r) (n : 0 ≤ N)
    (w : ∀ u ∈ D, |u.1-p.T| ≤ N*r^2) (g : Bdd D (H j) (M*r^(q-j))) :
    Bdd D (lag p H j) (N*M*r^(q+2-j)) := by
  intro x h
  rw [lag,abs_mul]
  refine (mul_le_mul (w _ h) (g _ h) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show q+2-(j:ℝ) = 2+(q-j) by ring,Real.rpow_add d,Real.rpow_two]
  ring

def price (p : Params) (M N : ℝ) := N*M + (M+p.a*(N*M))

theorem lag_partial (a : Caloric p H) (d : 0 < r) (m : 0 ≤ M) (n : 0 ≤ N)
    (s : Rect p D) (w : ∀ u ∈ D, |u.1-p.T| ≤ N*r^2)
    (g : ∀ j : ℕ, j ≤ 4 → Bdd D (H j) (M*r^(q-j))) :
    Partial D (chain (liftTime p H)) p.α (q+2) r (2*price p M N) := by
  have z := p.speed
  have b (j) (l : j ≤ 4) := lag_bound (p:=p) (H:=H) (j:=j) d n w (g j l)
  have u : Partial D (lag p H) p.α (q+2) r (2*price p M N) := by
    apply partial_of_smooth (W:=change p H) d (by unfold price; positivity) s
      (lag_dx a 2) (fun j _ => lag_dt a j)
    · intro j l
      apply (b j (by omega)).mono
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    intro j l
    apply ((g j (by omega)).add ((b (j+2) (by omega)).smul p.a)).mono
    rw [abs_of_pos z,Nat.cast_add,Nat.cast_ofNat,show q+2-(j+2:ℝ) = q-j by ring,
      show q+2-j-2 = q-j by ring,←mul_assoc,←add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg n m)) (by positivity)
  apply u.congr
  intro j k
  interval_cases j <;> exact fun _ _ => rfl

end Drift

end Ricci5.Kummer.Main
