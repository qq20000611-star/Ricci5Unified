import Ricci5.CapStrongDerivative

/-! # The square-integrable majorant on the complete model -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open MeasureTheory CapHeat
open Ricci5.CapMoments
namespace Core
variable {N : Type*} [MeasurableSpace N]

structure End (N : Type*) [MeasurableSpace N] where
  μ : Measure N
  R : N → ℝ
  measurable : Measurable R
  core : ∀ x, 1 ≤ R x
  S : ℕ → Set N
  cover : (⋃ j, S j) = univ
  sets : ∀ j, MeasurableSet (S j)
  lower : ∀ j x, x ∈ S j → (2:ℝ)^j ≤ R x
  V : ℝ
  finite : ∀ j, μ (S j) ≠ ⊤
  volume : ∀ j, μ.real (S j) ≤ V*((2:ℝ)^j)^4

def envelope (a : End N) (σ C : ℝ) (x : N) := C*(a.R x)^(-(σ+2))
variable {a : End N} {σ C : ℝ}
theorem envelope_integrable (a : End N) (hσ : 0 < σ) (hC : 0 ≤ C) :
    MemLp (envelope a σ C) 2 a.μ := by
  let f := fun x => ‖envelope a σ C x‖^2
  have m : Measurable (envelope a σ C) :=
    measurable_const.mul (a.measurable.pow_const _)
  rw [memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable]
  have le (j : ℕ) (x) (hx : x ∈ a.S j) :
      ‖f x‖ ≤ (C * ((2:ℝ)^j)^(-(σ+2)))^2 := by
    have b : 0 < a.R x := one_pos.trans_le (a.core x)
    rw [show f x = ‖envelope a σ C x‖^2 from rfl,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold envelope
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (a.lower j x hx) (by linarith)) hC) _
  have e (j : ℕ) : IntegrableOn f (a.S j) a.μ :=
    (integrableOn_const (C:=(C*((2:ℝ)^j)^(-(σ+2)))^2) (a.finite j)).mono'
      (m.norm.pow_const 2).aestronglyMeasurable ((ae_restrict_mem (a.sets j)).mono (le j))
  have b (j : ℕ) : ∫ x in a.S j, ‖f x‖ ∂a.μ ≤
      (C^2 * a.V) * ratio (2*σ)^j := by
    refine (le_abs_self _).trans ?_
    apply le_trans (norm_setIntegral_le_of_norm_le_const (a.finite j).lt_top
      (fun x hx => (norm_norm (f x)).trans_le (le j x hx)))
    apply (mul_le_mul_of_nonneg_left (a.volume j) (sq_nonneg _)).trans_eq
    have h : (((2:ℝ)^j)^(-(σ+2)))^2 * ((2:ℝ)^j)^4 = ratio (2*σ)^j := by
      have hk : 0 < (2:ℝ)^j := by positivity
      rw [← Real.rpow_mul_natCast hk.le, ← Real.rpow_natCast ((2:ℝ)^j) 4,
        ← Real.rpow_add hk, show -(σ+2)*(↑(2:ℕ):ℝ)+(↑(4:ℕ):ℝ) = -(2*σ) by push_cast;ring,
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (j:ℝ),
        Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      rfl
    rw [← h]; ring
  have t : IntegrableOn f (⋃ j, a.S j) a.μ :=
    integrableOn_iUnion_of_summable_integral_norm e
      (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        b ((summable_geometric_of_lt_one (ratio_pos _).le
          (ratio_lt_one (show 0 < 2*σ by positivity))).mul_left _))
  rwa [a.cover,integrableOn_univ] at t

end Core
end Ricci5.Kummer.MovingCap
