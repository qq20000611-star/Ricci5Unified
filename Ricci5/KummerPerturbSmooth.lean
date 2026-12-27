import Ricci5.KummerPerturbInverse

/-! Differentiating the Neumann inverse on the data space. The solution
space need not be complete and the reference map need not be onto.
In particular the formula applies without a bounded forward operator. -/
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Ricci5.InverseVariation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : Y →L[ℝ] X) (E : X →L[ℝ] Y) {C : ℝ}

/-- An explicit family, defined on the ambient space of perturbations.
Its inverse property is asserted only in the region of invertibility. -/
def perturbMap : Y →L[ℝ] X :=
  G.comp (1 + E.comp G : Y →L[ℝ] Y).inverse

variable [CompleteSpace Y]

private theorem invertible_factor (hG : ‖G‖ ≤ C) (hE : ‖E‖ * C ≤ 1/2) :
    (1 + E.comp G : Y →L[ℝ] Y).IsInvertible := by
  have small : ‖-(E.comp G)‖ < 1 := by
    rw [norm_neg]
    exact (E.opNorm_comp_le G).trans_lt
      ((mul_le_mul_of_nonneg_left hG (norm_nonneg E)).trans_lt (hE.trans_lt (by norm_num)))
  obtain ⟨U,hU⟩ := isUnit_one_sub_of_norm_lt_one small
  rw [sub_neg_eq_add] at hU
  exact ⟨ContinuousLinearEquiv.ofUnit U,hU⟩

/-- The explicit formula coincides with the bounded Neumann solution. -/
theorem perturbMap_spec (hG : ‖G‖ ≤ C) (hc : 0 ≤ C) (hE : ‖E‖ * C ≤ 1/2) :
    (∀ f u, u = G (f - E u) ↔ u = perturbMap G E f) ∧
    ‖perturbMap G E‖ ≤ 2*C ∧ ‖perturbMap G E - G‖ ≤ 2*C^2*‖E‖ := by
  obtain ⟨H,sol,b,d⟩ := perturb_inverse G E hG hc hE
  have inv := invertible_factor G E hG hE
  have eq : perturbMap G E = H := by
    ext f
    apply (sol f _).mp
    have e := inv.self_apply_inverse f
    change (1 + E.comp G : Y →L[ℝ] Y).inverse f + E (perturbMap G E f) = f at e
    exact congrArg G (eq_sub_of_add_eq e)
  rw [eq]
  exact ⟨sol,b,d⟩

/-- Smoothness in operator norm, including the endpoints of the
closed half-size region, since the larger unit region is open. -/
theorem perturbMap_contDiffAt {n : ℕ∞ω} (hG : ‖G‖ ≤ C) (hE : ‖E‖ * C ≤ 1/2) :
    ContDiffAt ℝ n (perturbMap G) E := by
  have a : ContDiffAt ℝ n (fun D : X →L[ℝ] Y => (1 + D.comp G : Y →L[ℝ] Y)) E :=
    contDiffAt_const.add (contDiffAt_id.clm_comp contDiffAt_const)
  exact contDiffAt_const.clm_comp (inverse_smooth (invertible_factor G E hG hE) a)

theorem perturbMap_smooth (hG : ‖G‖ ≤ C) (hE : ‖E‖ * C ≤ 1/2) :
    ContDiffAt ℝ ∞ (perturbMap G) E :=
  perturbMap_contDiffAt G E hG hE

/-- The Fréchet derivative applied to an arbitrary operator direction. -/
theorem perturbMap_fderiv (hG : ‖G‖ ≤ C) (hE : ‖E‖ * C ≤ 1/2) (D : X →L[ℝ] Y) :
    fderiv ℝ (perturbMap G) E D = -((perturbMap G E).comp (D.comp (perturbMap G E))) := by
  let L (t : ℝ) := E + t • D
  have L0 : L 0 = E := by simp [L]
  have dl : HasDerivAt L D 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const D).const_add E)
  have op : HasDerivAt (fun t => (1 + (L t).comp G : Y →L[ℝ] Y)) (D.comp G) 0 := by
    simpa only [ContinuousLinearMap.comp_zero,add_zero] using!
      (dl.clm_comp (hasDerivAt_const (0:ℝ) G)).const_add (1 : Y →L[ℝ] Y)
  have inv : (1 + (L 0).comp G : Y →L[ℝ] Y).IsInvertible := by
    rw [L0]
    exact invertible_factor G E hG hE
  have direct := (hasDerivAt_const (0:ℝ) G).clm_comp (inverse_deriv inv op)
  rw [L0,ContinuousLinearMap.zero_comp,zero_add,ContinuousLinearMap.comp_neg] at direct
  have diff : DifferentiableAt ℝ (perturbMap G) (L 0) := by
    rw [L0]
    exact (perturbMap_contDiffAt (n:=1) G E hG hE).differentiableAt one_ne_zero
  have chain := diff.hasFDerivAt.comp_hasDerivAt 0 dl
  rw [L0] at chain
  exact chain.unique direct

theorem perturbMap_fderiv_bound (hG : ‖G‖ ≤ C) (hc : 0 ≤ C) (hE : ‖E‖ * C ≤ 1/2) :
    ‖fderiv ℝ (perturbMap G) E‖ ≤ 4*C^2 := by
  have h := (perturbMap_spec G E hG hc hE).2.1
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro D
  rw [perturbMap_fderiv G E hG hE,norm_neg]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [show 4*C^2*‖D‖ = (2*C)*(‖D‖*(2*C)) by ring]
  exact mul_le_mul h ((D.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))) (norm_nonneg _) (by positivity)

end Ricci5.InverseVariation
