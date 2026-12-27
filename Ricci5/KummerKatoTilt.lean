import Ricci5.KummerKatoOuter

/-! # Comparison of the nonnegative angular defect with a family of vanishing mass -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

def tilt (H : FrameJet.Field) (y : EulerShell) :=
  1/y.1^2 * (48/y.1^6 * gap (H (coords y)) / value H 1 (coords y)^3)

def balance (H : FrameJet.Field) (C M : ℝ) (n : ℕ) (y : EulerShell) :=
  density (flow H (reg n) n) y + charge C M n * shell n y

theorem tilt_nonneg (H : FrameJet.Field) (y : EulerShell) : 0 ≤ tilt H y := by
  have := value_pos one_pos H (coords y)
  have := gap_nonneg (H (coords y))
  unfold tilt
  positivity

theorem Static.tilt_cont (p : Static H C) : ContinuousOn (tilt H) (regularBox 1) := by
  intro y m
  have f := FD_of_C2 (p.normal.some.tensor.c2 m)
  have d (i j) := (f i j).continuousAt.comp coords_cont.continuousAt
  have h := (value_diff f one_pos).continuousAt.comp coords_cont.continuousAt
  have a : 0 < y.1 := zero_lt_one.trans m.1
  apply ContinuousAt.continuousWithinAt
  have r : ContinuousAt Prod.fst y := continuous_fst.continuousAt
  exact (continuousAt_const.div (r.pow 2) (pow_ne_zero _ a.ne')).mul
    (((continuousAt_const.div (r.pow 6) (pow_ne_zero _ a.ne')).mul
      (((d 1 0).pow 2).add ((d 2 0).pow 2))).div (h.pow 3)
      (pow_ne_zero _ (value_pos one_pos _ _).ne'))

theorem Static.comparison (p : Static H C) (b : Control M) (m : y ∈ regularBox 1) (n : ℕ) :
    probe n y.1 * (48/y.1^6 * gap (H (coords y)) / value H (reg n) (coords y)^3) ≤
      balance H C M n y :=
  (p.flow_bound (reg_pos n) n m).trans (add_le_add_right (p.outer_cost m b n) _)

theorem Static.bal_nonneg (p : Static H C) (b : Control M) (n : ℕ) :
    0 ≤ᵐ[μ] balance H C M n := by
  filter_upwards [ae_box one_pos] with y m
  refine le_trans ?_ (p.comparison b m n)
  have := gap_nonneg (H (coords y))
  have := value_pos (reg_pos n) H (coords y)
  have q : 0 ≤ probe n y.1 := mul_nonneg (cutoff_nonneg _) (by positivity)
  change 0 ≤ _
  positivity

theorem Static.bal_limit (p : Static H C) (b : Control M) :
    ∀ᵐ y ∂μ, ∀ᶠ n in atTop, tilt H y ≤ balance H C M n y := by
  filter_upwards [ae_box one_pos] with y m
  filter_upwards [far_gone y] with n j
  refine le_trans ?_ (p.comparison b m n)
  have k : y.1 < unit n := not_le.mp j
  have s := unit_pos n
  have e : 2*y.1/(2*unit n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [probe,cut,cutoff_inner e,one_mul,tilt]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := gap_nonneg (H (coords y))
  have d := value_pos (reg_pos n) H (coords y)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ d.le (value_le _ _ n) 3)

end Ricci5.Kato
