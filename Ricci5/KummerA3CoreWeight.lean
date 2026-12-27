import Ricci5.KummerA3Coercivity
import Ricci5.KummerA3WindowFreezing

/-! # Core growth from the weighted local norm and the unscaled radial comparison -/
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

/-- Reading a section on the unit ball of the physical X space. -/
def UnitBound (u : Cylinders a p K) (B : ℝ) : Prop :=
  ∀ n (v : Ball X n) y, u.eval n v.val y ≤ B * a.weight n y

open Core CapHeat
variable {N E W : Type*} [MeasurableSpace N] [MetricSpace N]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {b : Atlas N W E} {J : Set ℝ} {e : End N}

/-- The constants in the pointwise comparison of radii and in the
    bundle trivializations are independent of the exhaustion. The log
    variation constant can depend on the individual chart point. -/
def core_weight {c : b.Windows (u.probes m x) J}
    (hm : Tendsto m atTop atTop) (hk : 0 ≤ k) (hb : 0 ≤ B)
    (bound : u.UnitBound B)
    (chart : ∀ t ∈ J, ∀ z y, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∃ v : P (m n), s.Connects s.a C (m n) (a.base _ (x n)) (a.base _ v) ∧
      e.R y * s.a _ (a.base _ (x n)) ≤ k * (s.a _ (a.base _ v) + a.r _ v) ∧
      ∀ w, ‖b.u (c.jet n w (t,z,y))‖ ≤
        k * u.eval _ w.val v / s.A _ (a.base _ (x n))) :
    Weighted e c s.σ where
  B := k * B * s.weightCost k
  constant := mul_nonneg (mul_nonneg hk hb) (s.weightCost_nn hk)
  unit t ht z y := by
    obtain ⟨D,hD,h⟩ := chart t ht z y
    filter_upwards [h,hm.eventually (s.window hD)] with n hn fr w
    obtain ⟨v,near,scale,read⟩ := hn
    have g := fr _ _ near 0 (a.r _ v) (e.R y) k le_rfl (a.lower _ _)
      (one_pos.trans_le (e.core y)) hk (by simpa only [add_zero] using scale)
    rw [s.base_weight] at g
    refine (read w).trans ?_
    calc
      _ ≤ k * (B * a.weight _ v) / s.A _ (a.base _ (x n)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bound _ w v) hk)
          (s.A_pos _ _).le
      _ = k * B * (a.weight _ v / s.A _ (a.base _ (x n))) := by ring
      _ ≤ _ := by
        rw [mul_assoc (k*B) (s.weightCost k)]
        exact mul_le_mul_of_nonneg_left g (mul_nonneg hk hb)

end Cylinders

end Ricci5.Kummer.MovingCap
