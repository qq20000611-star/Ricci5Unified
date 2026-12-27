import Ricci5.KummerA3CoreWeight

/-! # One weight bound for both the neck and the lateral Dirichlet limit -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
namespace Cylinders
variable {A P X Y Z : ℕ → Type*} {s : Scales A} {a : Sites s P}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
  [∀ n, NormedAddCommGroup (Z n)] [∀ n, NormedSpace ℝ (Z n)]
  {p : ∀ n, Problem (X n) (Y n) (Z n)} {K C B k : ℝ}
variable {u : Cylinders a p K} {m : ℕ → ℕ} {x : ∀ n, P (m n)}

open Hopf FlatCone FlatHeat
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {g : Flat.Lift (u.probes m x) E W s.σ}

/-- Radius b may be the radius of the point (neck) or the radius of
    the domain (outer collar). The factor 2 on the normal coordinate
    only has to hold eventually on the current closed annulus. -/
def flat_read (u : Cylinders a p K) (m : ℕ → ℕ) (x : ∀ n, P (m n))
    (g : Flat.Lift (u.probes m x) E W s.σ) (k C : ℝ) (n : ℕ) (t z : ℝ) (y : Source) : Prop :=
  ∃ b : ℝ, ∃ v : P (m n),
    s.Connects s.a C (m n) (a.base _ (x n)) (a.base _ v) ∧
    s.a _ (a.base _ (x n)) ≤ b ∧ a.r _ (x n) ≤ b ∧
    Real.sqrt (mass y) * b ≤ 2 * a.r _ v ∧
    ∀ w, ‖g.field n w (t,z,y)‖ ≤ k * u.eval _ w.val v / a.weight _ (x n)

theorem flat_weight (hm : Tendsto m atTop atTop) (hc : 0 ≤ C)
    (hk : 0 ≤ k) (hb : 0 ≤ B) (bound : u.UnitBound B)
    (cost : k*B*s.weightCost 4 ≤ g.C) :
    ∀ᶠ n in atTop, ∀ t z y, 0 < mass y → u.flat_read m x g k C n t z y →
      ∀ w, ‖g.field n w (t,z,y)‖ ≤ g.C * mass y ^ (-s.σ/2) := by
  filter_upwards [hm.eventually (s.window hc)] with n fr t z y hy read w
  obtain ⟨b,v,near,ba,br,h,rd⟩ := read
  have hs := Real.sqrt_pos.mpr hy
  have scale := mul_le_mul_of_nonneg_left (add_le_add ba br) hs.le
  have r := fr _ _ near _ _ _ 4 (a.lower _ (x n)) (a.lower _ v) hs (by norm_num)
    (by linarith [s.pos (m n) (a.base _ v)])
  have power : Real.sqrt (mass y) ^ (-s.σ) = mass y ^ (-s.σ/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hy.le]
    congr 1
    ring
  rw [power] at r
  refine (rd w).trans ?_
  calc
    _ ≤ k * (B * a.weight _ v) / a.weight _ (x n) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bound _ w v) hk)
        (a.positive _ _).le
    _ = k * B * (a.weight _ v / a.weight _ (x n)) := by ring
    _ ≤ k * B * (s.weightCost 4 * mass y ^ (-s.σ/2)) :=
      mul_le_mul_of_nonneg_left r (mul_nonneg hk hb)
    _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right cost (by positivity)

end Cylinders

end Ricci5.Kummer.MovingCap
