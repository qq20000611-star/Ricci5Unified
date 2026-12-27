import Ricci5.KummerTips
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Passing from single-tip scalar parameters to the joint space of
sixteen periods. Each coordinate projection is a contraction in the
supremum norm, so no order-dependent loss occurs in the pullback. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry

theorem sum_projection_bounds {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Tip → ℝ → F} {M : ℕ → ℝ}
    (sm : ∀ t, ContDiffOn ℝ (⊤ : ℕ∞) (B t) (ball (1:ℝ) (1/2)))
    (bd : ∀ t n b, b ∈ ball (1:ℝ) (1/2) → ‖iteratedDeriv n (B t) b‖ ≤ M n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Tip → ℝ => ∑ t, B t (u t)) (ball 1 (1/2)) ∧
    ∀ n u, u ∈ ball (1:Tip → ℝ) (1/2) →
      ‖iteratedFDeriv ℝ n (fun v : Tip → ℝ => ∑ t, B t (v t)) u‖ ≤
        (Fintype.card Tip : ℝ) * M n := by
  let L (t : Tip) : (Tip → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj t
  have proj (t : Tip) : ‖L t‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact norm_le_pi_norm u t
  have hit (t : Tip) : Set.MapsTo (L t) (ball (1:Tip → ℝ) (1/2)) (ball (1:ℝ) (1/2)) := by
    intro u hu
    rw [mem_ball,dist_eq_norm] at hu ⊢
    exact (norm_le_pi_norm (u-1) t).trans_lt hu
  have ds (t : Tip) : ContDiffOn ℝ (⊤ : ℕ∞) (B t ∘ L t) (ball (1:Tip → ℝ) (1/2)) :=
    (sm t).comp (L t).contDiff.contDiffOn (hit t)
  refine ⟨ContDiffOn.sum (f:=fun t => B t ∘ L t) fun t _ => ds t,?_⟩
  intro n u hu
  have h (t : Tip) (_ : t ∈ Finset.univ) : ContDiffAt ℝ n (B t ∘ L t) u :=
    ((ds t).contDiffAt (isOpen_ball.mem_nhds hu)).of_le (by simp)
  change ‖iteratedFDeriv ℝ n (fun v => ∑ t, (B t ∘ L t) v) u‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply h]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t : Tip, M n := by
      apply Finset.sum_le_sum
      intro t _
      have op : IsOpen ((L t) ⁻¹' ball (1:ℝ) (1/2)) :=
        isOpen_ball.preimage (L t).continuous
      have e := (L t).iteratedFDerivWithin_comp_right (i:=n) (sm t)
        isOpen_ball.uniqueDiffOn op.uniqueDiffOn (hit t hu) (by simp)
      rw [iteratedFDerivWithin_of_isOpen _ op (hit t hu),
        iteratedFDerivWithin_of_isOpen _ isOpen_ball (hit t hu)] at e
      rw [e]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have prod : (∏ _i : Fin n, ‖L t‖) ≤ 1 := by
        simpa using pow_le_one₀ (norm_nonneg _) (proj t) (n:=n)
      refine (mul_le_of_le_one_right (norm_nonneg _) prod).trans ?_
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact bd t n _ (hit t hu)
    _ = (Fintype.card Tip : ℝ) * M n := by simp

end Ricci5.Kummer.RealGeometry
