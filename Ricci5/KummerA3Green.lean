import Ricci5.KummerA3Radius

/-! # Testing the factored stationary operator on dyadic cutoffs -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open MeasureTheory CapHeat
open Ricci5.CapMoments
namespace Core
variable {N : Type*} [MeasurableSpace N]
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {a : End N} {u : N → E} {W : N → H} {C : ℝ}

def energy (χ : N → ℝ) (W : N → H) (x : N) := ‖χ x • W x‖^2
def cross (χ : N → ℝ) (W : N → H) (T : N → E →L[ℝ] H) (u : N → E) (x : N) :=
  ⟪χ x • W x,T x (u x)⟫

/-- W collects covariant gradients on the rough blocks and both d and
    its adjoint on the two-forms. T is the commutator with a radial
    cutoff. The weak identity tests against χ²u. -/
structure Green (a : End N) (u : N → E) (W : N → H) where
  χ : ℕ → N → ℝ
  T : ℕ → N → E →L[ℝ] H
  K : ℝ
  pos : 0 ≤ K
  one : ∀ j n, j < n → ∀ x ∈ a.S j, χ n x = 1
  support : ∀ n x, x ∉ a.S n → T n x = 0
  derivative : ∀ n x, ‖T n x‖ ≤ K / (2:ℝ)^n
  finite : ∀ n, Integrable (energy (χ n) W) a.μ
  mixed : ∀ n, Integrable (cross (χ n) W (T n) u) a.μ
  error : ∀ n, Integrable (fun x => ‖T n x (u x)‖^2) a.μ
  weak : ∀ n, (∫ x, energy (χ n) W x ∂a.μ) +
    2 * (∫ x, cross (χ n) W (T n) u x ∂a.μ) = 0

namespace Green
variable (g : Green a u W)

theorem estimate (n : ℕ) :
    (∫ x, energy (g.χ n) W x ∂a.μ) ≤ 4 * ∫ x, ‖g.T n x (u x)‖^2 ∂a.μ := by
  have h (x : N) : -4 * cross (g.χ n) W (g.T n) u x ≤
      energy (g.χ n) W x + 4 * ‖g.T n x (u x)‖^2 := by
    let v := g.χ n x • W x
    let w := g.T n x (u x)
    have le := (neg_le_abs ⟪v,w⟫).trans (abs_real_inner_le_norm v w)
    change -4 * ⟪v,w⟫ ≤ ‖v‖^2 + 4 * ‖w‖^2
    nlinarith [sq_nonneg (‖v‖ - 2*‖w‖)]
  have le := integral_mono ((g.mixed n).const_mul (-4:ℝ))
    ((g.finite n).add ((g.error n).const_mul (4:ℝ))) h
  simp only [Pi.add_apply] at le
  rw [integral_const_mul,integral_add (g.finite n) ((g.error n).const_mul _),integral_const_mul] at le
  linarith [g.weak n]

theorem small (hc : 0 ≤ C) (hu : ∀ x, ‖u x‖ ≤ C/a.R x^2) (n : ℕ) :
    (∫ x, ‖g.T n x (u x)‖^2 ∂a.μ) ≤ (g.K*C)^2 * a.V / ((2:ℝ)^n)^2 := by
  let r := (2:ℝ)^n
  have hr : 0 < r := by unfold r; positivity
  have hp := g.pos
  have sup (x : N) (hx : x ∈ a.S n) : ‖‖g.T n x (u x)‖^2‖ ≤ (g.K/r*(C/r^2))^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((g.T n x).le_of_opNorm_le_of_le
      (g.derivative n x) ((hu x).trans (div_le_div_of_nonneg_left hc (sq_pos_of_pos hr)
        (pow_le_pow_left₀ hr.le (a.lower n x hx) 2)))) 2
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=a.S n)
    (fun x hx => by simp [g.support n x hx])]
  refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const (a.finite n).lt_top sup).trans
    ((mul_le_mul_of_nonneg_left (a.volume n) (sq_nonneg _)).trans_eq ?_))
  change (g.K/r*(C/r^2))^2 * (a.V * r^4) = (g.K*C)^2 * a.V / r^2
  field_simp

include g in
theorem vanish [TopologicalSpace N] [a.μ.IsOpenPosMeasure] (hc : 0 ≤ C)
    (hu : ∀ x, ‖u x‖ ≤ C/a.R x^2) (cont : Continuous W) : W = 0 := by
  have lim : Tendsto (fun n : ℕ => 4 * ((g.K*C)^2 * a.V / ((2:ℝ)^n)^2)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
    simpa using! (h.const_div_atTop ((g.K*C)^2 * a.V)).const_mul (4:ℝ)
  have localZero (j : ℕ) : ∀ᵐ x ∂a.μ, x ∈ a.S j → W x = 0 := by
    have eq (n : ℕ) (h : j < n) : EqOn (energy (g.χ n) W) (fun x => ‖W x‖^2) (a.S j) :=
      fun x hx => by simp only [energy,g.one j n h x hx,one_smul]
    have hi := (g.finite (j+1)).integrableOn.congr_fun (eq (j+1) (by omega)) (a.sets j)
    have le : (∫ x in a.S j, ‖W x‖^2 ∂a.μ) ≤ 0 := by
      apply ge_of_tendsto lim
      filter_upwards [eventually_gt_atTop j] with n hn
      rw [←setIntegral_congr_fun (a.sets j) (eq n hn)]
      exact (setIntegral_le_integral (g.finite n) (.of_forall fun _ => sq_nonneg _)).trans
        ((g.estimate n).trans (mul_le_mul_of_nonneg_left (g.small hc hu n) (by norm_num)))
    have zero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp
      (le.antisymm (integral_nonneg fun _ => sq_nonneg _))
    apply (ae_restrict_iff' (a.sets j)).mp
    filter_upwards [zero] with x hx
    change ‖W x‖^2 = 0 at hx
    simpa using hx
  refine Measure.eq_of_ae_eq (μ:=a.μ) ?_ cont continuous_const
  filter_upwards [ae_all_iff.mpr localZero] with x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, a.S j from by rw [a.cover]; trivial)
  exact hx j hj

end Green

end Core
end Ricci5.Kummer.MovingCap
