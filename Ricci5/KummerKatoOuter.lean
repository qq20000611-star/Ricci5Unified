import Ricci5.KummerKatoStokes

/-! # Decay of the boundary error without asymptotic expansion of the field -/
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

def reg (n : ℕ) := 1 / unit n ^ 2

theorem reg_pos (n : ℕ) : 0 < reg n := by have := unit_pos n; unfold reg; positivity

theorem reg_le (n : ℕ) : reg n ≤ 1 := by
  have h : 1 ≤ unit n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  exact (div_le_one (by have := unit_pos n; positivity)).mpr (one_le_pow₀ h)

theorem value_le (H : FrameJet.Field) (x : Space4) (n : ℕ) :
    value H (reg n) x ≤ value H 1 x := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (value_pos one_pos H x).le
  simp only [value,Function.comp_apply,root_four (weight_pos (reg_pos n) H x).le,
    root_four (weight_pos one_pos H x).le]
  exact add_le_add_right (reg_le n) _

theorem Static.outer (p : Static H C) (h : y ∈ regularBox 1) (u : unit n ≤ y.1) :
    value H (reg n) (coords y) ≤ root (C+1)/Real.sqrt (unit n) := by
  have j := unit_pos n
  have b := p.constant
  have k := root_pos (by positivity : 0 < C+1)
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [value,Function.comp_apply,root_four (weight_pos (reg_pos n) _ _).le,div_pow,
    root_four (by positivity),show Real.sqrt (unit n)^4 = unit n^2 by
      rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt j.le],add_div]
  exact add_le_add_left ((p.decay _ h).trans
    (div_le_div_of_nonneg_left b (by positivity) (pow_le_pow_left₀ j.le u 2))) _

def charge (C M : ℝ) (n : ℕ) := 6*M*root (C+1)/Real.sqrt (unit n)

theorem charge_pos (c : 0 ≤ C) (b : 0 ≤ M) (n : ℕ) : 0 ≤ charge C M n := by
  have := root_pos (by positivity : 0 < C+1)
  unfold charge
  positivity

theorem charge_zero (C M : ℝ) : Tendsto (charge C M) atTop (𝓝 0) := by
  have h : Tendsto unit atTop atTop := tendsto_atTop_mono
    (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h)

def Control (M : ℝ) := 0 ≤ M ∧ ∀ t, |deriv cutoff t|≤M ∧ |deriv (deriv cutoff) t|≤M

theorem Static.outer_cost (p : Static H C) (h : y ∈ regularBox 1) (b : Control M) (n : ℕ) :
    value H (reg n) (coords y) * err n y.1 ≤ charge C M n * Kato.shell n y := by
  have j : 1 < y.1 := h.1
  have s := unit_pos n
  by_cases k : y.1 < unit n ∨ 2*unit n < y.1
  · rw [err_off (zero_lt_one.trans j) k,mul_zero]
    exact mul_nonneg (charge_pos p.constant b.1 _) (shell_nonneg _ _)
  push Not at k
  have l : y ∈ region n := ⟨⟨s.trans_le k.1,by linarith [k.2]⟩,mem_univ _⟩
  rw [Kato.shell,Set.indicator_of_mem l]
  have w := value_pos (reg_pos n) H (coords y)
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) w.le).trans ?_
  refine (mul_le_mul (p.outer h k.1) (err_bound j k.1 b.1 b.2)
    (abs_nonneg _) (w.le.trans (p.outer h k.1))).trans_eq ?_
  unfold charge
  simp only [div_eq_mul_inv]
  ring

end Ricci5.Kato
