import Ricci5.KummerInverseVariation
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer of the inverse under an operator perturbation.
The Neumann series is taken on the data space Y. No completeness
assumption on the solution space X is needed. -/
noncomputable section
namespace Ricci5.InverseVariation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem perturb_inverse (G : Y →L[ℝ] X) (E : X →L[ℝ] Y) {C : ℝ}
    (hG : ‖G‖ ≤ C) (hc : 0 ≤ C) (hE : ‖E‖ * C ≤ 1/2) :
    ∃ H : Y →L[ℝ] X, (∀ f u, u = G (f - E u) ↔ u = H f) ∧
      ‖H‖ ≤ 2*C ∧ ‖H-G‖ ≤ 2*C^2*‖E‖ := by
  have small : ‖-(E.comp G)‖ < 1 := by
    rw [norm_neg]
    exact (E.opNorm_comp_le G).trans_lt
      ((mul_le_mul_of_nonneg_left hG (norm_nonneg E)).trans_lt (hE.trans_lt (by norm_num)))
  obtain ⟨U,hU⟩ := isUnit_one_sub_of_norm_lt_one small
  let S : Y →L[ℝ] Y := ↑(U⁻¹)
  let H := G.comp S
  have eq (y : Y) : (U : Y →L[ℝ] Y) y = y + E (G y) := by
    rw [hU,sub_neg_eq_add]; rfl
  have left (y : Y) : S (y + E (G y)) = y := by
    rw [← eq]
    exact congrArg (fun T : Y →L[ℝ] Y => T y) U.inv_val
  have right (y : Y) : S y + E (H y) = y := by
    change S y + E (G (S y)) = y
    rw [← eq]
    exact congrArg (fun T : Y →L[ℝ] Y => T y) U.val_inv
  have solved (f : Y) : H f = G (f - E (H f)) :=
    congrArg G (eq_sub_of_add_eq (right f))
  have unique (f : Y) (u : X) : u = G (f - E u) ↔ u = H f := by
    constructor
    · intro e
      have r := left (f - E u)
      rw [← e, sub_add_cancel] at r
      exact e.trans (congrArg G r.symm)
    · rintro rfl
      exact solved f
  have resolvent : H-G = -(G.comp (E.comp H)) := by
    ext f
    have e := solved f
    rw [map_sub] at e
    change H f - G f = -G (E (H f))
    conv_lhs => rw [e]
    rw [sub_right_comm,sub_self,zero_sub]
  have dist : ‖H-G‖ ≤ ‖E‖ * C * ‖H‖ := by
    rw [resolvent,norm_neg]
    refine (G.opNorm_comp_le _).trans ?_
    rw [mul_comm ‖E‖ C,mul_assoc]
    exact mul_le_mul hG (E.opNorm_comp_le H) (norm_nonneg _) hc
  have bound : ‖H‖ ≤ 2*C := by
    have h := (norm_sub_norm_le H G).trans
      (dist.trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _)))
    linarith
  refine ⟨H,unique,bound,dist.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left bound (mul_nonneg (norm_nonneg E) hc)).trans_eq (by ring)

/-- A two-sided inverse for A transfers to a two-sided inverse for A+E. -/
theorem perturb_bijective (A : X →L[ℝ] Y) (G : Y →L[ℝ] X) (E : X →L[ℝ] Y) {C : ℝ}
    (left : ∀ u, G (A u) = u) (right : ∀ f, A (G f) = f)
    (hG : ‖G‖ ≤ C) (hc : 0 ≤ C) (hE : ‖E‖ * C ≤ 1/2) :
    ∃ H : Y →L[ℝ] X, (∀ u, H ((A+E) u) = u) ∧ (∀ f, (A+E) (H f) = f) ∧
      ‖H‖ ≤ 2*C ∧ ‖H-G‖ ≤ 2*C^2*‖E‖ := by
  obtain ⟨H,sol,b,d⟩ := perturb_inverse G E hG hc hE
  refine ⟨H,fun u => ?_,fun f => ?_,b,d⟩
  · symm
    apply (sol _ _).mp
    change u = G ((A u + E u) - E u)
    rw [add_sub_cancel_right,left]
  · have e := congrArg A ((sol f (H f)).mpr rfl)
    rw [right] at e
    exact eq_sub_iff_add_eq.mp e

end Ricci5.InverseVariation
