import Ricci5.KummerPipeEscape

/-! # Compactness of possible violations of the comparison bound -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pipe

open Kummer.AxisHeat Outer
open scoped RealInnerProductSpace
variable {z y : Y} {x : E} {a b c C r s t M T ε : ℝ} {F G H : Field} {i j : Ix}
    {P Q : ℝ → ℝ}

def block (T M ε : ℝ) : Set Y :=
  (Icc 0 T ×ˢ Metric.closedBall 0 ((M+1)/ε)) ∩ {y | ε/(M+1) ≤ ‖off y.2‖}

theorem compact (T M ε : ℝ) : IsCompact (block T M ε) :=
  (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const (off.continuous.comp continuous_snd).norm)

theorem sub (h : 0 ≤ M) (v : 0 < ε) : block T M ε ⊆ side T :=
  fun _ k => ⟨k.1.1,lt_of_lt_of_le (div_pos v (by positivity)) k.2⟩

theorem norm_eq (x : E) : ‖x‖^2 = (x 0)^2 + ‖off x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ (n:=4)]
  simp [Real.norm_eq_abs]

theorem drift_eq (z : Y) :
    drift z = (‖off z.2‖^2)⁻¹ + ‖z.2‖^2 + 11*z.1 := by
  rw [norm_eq,drift,bubble]
  ring

theorem support (h : 0 ≤ M) (j : 0 ≤ C) (v : 0 < ε) (k : y ∈ side T)
    (a : roof C ε y < M / ‖off y.2‖) : y ∈ block T M ε := by
  let R := ‖off y.2‖
  have r : 0 < R := k.2
  have f : 0 ≤ C*flow y := by unfold flow; positivity
  have g : 0 ≤ ε*(11*y.1) := by have := k.1.1; positivity
  rw [roof,drift_eq,mul_add ε,mul_add ε,←div_eq_mul_inv] at a
  have b : ε / R^2 + ε * ‖y.2‖^2 < (M+1)/R := by
    have u : M / R < (M+1)/R := div_lt_div_of_pos_right (lt_add_one _) r
    change _ + (ε/R^2 + _ + _) < M/R at a
    linarith
  have w : ε / R < M+1 := by
    have d := (le_add_of_nonneg_right (mul_nonneg v.le (sq_nonneg ‖y.2‖))).trans_lt b
    rw [sq,←div_div] at d
    exact (div_lt_div_iff_of_pos_right r).mp d
  refine ⟨⟨k.1,?_⟩,(div_le_iff₀ (show 0 < M+1 by positivity)).mpr (show ε ≤ R*(M+1) by linarith [(div_lt_iff₀ r).mp w])⟩
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ v]
  have t : ε * ‖y.2‖^2 < (M+1) / R := (le_add_of_nonneg_left (by positivity)).trans_lt b
  have p := (mul_lt_mul_of_pos_left t v).trans (by
    rw [←mul_div_assoc,mul_comm ε, mul_div_assoc]; exact mul_lt_mul_of_pos_left w (by positivity))
  exact le_of_sq_le_sq (by rw [mul_pow]; nlinarith only [p]) (by positivity)

end Ricci5.Pipe
