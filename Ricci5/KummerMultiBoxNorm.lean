import Ricci5.KummerTips
import Ricci5.KummerBoxAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Operations

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! From uniform Hölder estimates on all unit directions to operator
norm estimates for the derivatives and their spatial differences.
The empty tuple of directions covers order zero. -/
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder

theorem multi_norm_of_unit_ball {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    {L : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Y} {C : ℝ}
    (bound : ∀ d : Fin n → X, (∀ i, ‖d i‖ ≤ 1) → ‖L d‖ ≤ C) : ‖L‖ ≤ C := by
  have nn : 0 ≤ C := (norm_nonneg _).trans (bound 0 (by simp))
  apply ContinuousMultilinearMap.opNorm_le_bound nn
  intro m
  let d (i : Fin n) := ‖m i‖⁻¹ • m i
  have unit (i) : ‖d i‖ ≤ 1 := by
    by_cases h : m i = 0
    · simp [d,h]
    · simp [d,norm_smul,h]
  have repr : L m = (∏ i, ‖m i‖) • L d := by
    rw [← L.map_smul_univ]
    apply congrArg L
    funext i
    by_cases h : m i = 0 <;> simp [d,h]
  have prod : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [repr,norm_smul,Real.norm_eq_abs,abs_of_nonneg prod,mul_comm]
  exact mul_le_mul_of_nonneg_right (bound d unit) prod

theorem multi_box_norm {f : (Tip → ℝ) → E → ℝ} {S : Set E} {t α : ℝ}
    {u : Tip → ℝ} {M : ℕ → ℝ} (ht : 0 < t)
    (sm : ∀ x ∈ S, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => f v x) u)
    (box : ∀ n, ∀ d : Fin n → (Tip → ℝ), (∀ k, ‖d k‖ ≤ 1) →
      Box S t α (fun x => iteratedFDeriv ℝ n (fun v => f v x) u d) (M n)) :
    ∀ x ∈ S, (∀ n, ‖iteratedFDeriv ℝ n (fun v => f v x) u‖ ≤ M n) ∧
      ∀ z ∈ S, ∀ n, ‖iteratedFDeriv ℝ n (fun v => f v x - f v z) u‖ ≤
        M n * (‖x-z‖^α / t^α) := by
  intro x hx
  constructor
  · intro n
    apply multi_norm_of_unit_ball
    intro d unit
    rw [Real.norm_eq_abs]
    exact (box n d unit).sup x hx
  · intro z hz n
    have h (y) (hy : y ∈ S) : ContDiffAt ℝ n (fun v => f v y) u :=
      (sm y hy).of_le (by simp)
    change ‖iteratedFDeriv ℝ n ((fun v => f v x) - (fun v => f v z)) u‖ ≤ _
    rw [iteratedFDeriv_sub_apply (h x hx) (h z hz)]
    apply multi_norm_of_unit_ball
    intro d unit
    rw [sub_apply,Real.norm_eq_abs,← mul_div_assoc,
      le_div_iff₀ (Real.rpow_pos_of_pos ht α),mul_comm]
    exact (box n d unit).osc x hx z hz

end Ricci5.Kummer.RealGeometry
