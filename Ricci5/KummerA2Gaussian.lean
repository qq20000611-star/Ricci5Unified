import Ricci5.KummerA2Lag

/-! # Polynomially weighted decay on a positive time window -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

open Real
def argument (z : Y) := ‖z.2‖^2 / (4*z.1)
def gaussian (z : Y) := exp (-argument z)
def term (a : ℝ → ℝ) (P : E → ℝ) (z : Y) := a z.1 * gaussian z * P z.2

theorem window_pos {t : ℝ} (h : t ∈ window) : 0 < t :=
  lt_of_lt_of_le (by norm_num : 0 < (1/4:ℝ)) h.1

theorem size_le {z : Y} (t : z.1 ∈ window) : size z ≤ 16*(1+argument z) := by
  have p := window_pos t
  have r : ‖z.2‖^2 /16 ≤ argument z :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [t.2])
  rw [size,Prod.norm_def,Real.norm_of_nonneg p.le]
  rcases le_total z.1 ‖z.2‖ with h|h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (‖z.2‖ - 1)]
  · rw [max_eq_left h]; nlinarith [sq_nonneg ‖z.2‖,t.2]

theorem gauss_bound (n : ℕ) {z : Y} (t : z.1 ∈ window) :
    gaussian z * size z ^ n ≤ 16^n * n.factorial * exp 1 := by
  have p := window_pos t
  have q : 0 ≤ argument z := div_nonneg (sq_nonneg _) (by positivity)
  have h := pow_le_pow_left₀ (size_pos z).le (size_le t) n
  rw [mul_pow] at h
  have e := (div_le_iff₀ (show 0 < (n.factorial : ℝ) by positivity)).mp
    (pow_div_factorial_le_exp (1+argument z) (by positivity) n)
  calc
    _ ≤ exp (-argument z) * (16^n*(exp (1+argument z)*n.factorial)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left e (by positivity)))
        (exp_pos _).le
    _ = 16^n*n.factorial*(exp (-argument z)*exp (1+argument z)) := by ring
    _ = _ := by rw [←exp_add,add_comm (1:ℝ),neg_add_cancel_left]

theorem Lag.fast {a : ℝ → ℝ} (h : Lag a) : Rapid (fun z => a z.1 * gaussian z) := by
  obtain ⟨M,m,b⟩ := h.bound
  intro n
  refine ⟨max 1 (M*(16^n*n.factorial*exp 1)),le_max_left _ _,fun z => ?_⟩
  by_cases e : z.1 ∈ window
  · rw [abs_mul,abs_of_pos (show 0 < gaussian z from exp_pos _),mul_assoc]
    exact (mul_le_mul (b _) (gauss_bound n e)
      (mul_nonneg (exp_pos _).le (pow_pos (size_pos _) _).le)
      (zero_le_one.trans m)).trans (le_max_right _ _)
  dsimp only
  rw [h.outside _ e,zero_mul,abs_zero,zero_mul]
  exact zero_le_one.trans (le_max_left _ _)

theorem term_rapid {a : ℝ → ℝ} {P : E → ℝ} (h : Lag a) (p : Poly P) : Rapid (term a P) := by
  obtain ⟨n,M,m,b⟩ := p.growth
  exact h.fast.mul (g:=fun z => P z.2) (m:=n) m b

end Ricci5.Kummer.AxisHeat
