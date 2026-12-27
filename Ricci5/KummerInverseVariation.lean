import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! B2, line 569. Differentiation on fixed real Banach spaces.
This argument requires a common domain and range for the operators. The
identifications of the geometric spaces and the uniform estimates for
the coefficient operators must be supplied separately. -/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Ricci5.InverseVariation

variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

section Parameters
variable {A : E → X →L[ℝ] Y} {f : E → Y} {p : E}
    {A' : E →L[ℝ] X →L[ℝ] Y} {f' : E →L[ℝ] Y}

omit [NormedSpace ℝ E] in
/-- Invertibility at the base point suffices for a local family of inverses. -/
theorem eventually_invertible (h : (A p).IsInvertible) (ha : ContinuousAt A p) :
    ∀ᶠ z in 𝓝 p, (A z).IsInvertible :=
  ha.eventually h.eventually_nhds

theorem inverse_smooth {n : ℕ∞ω} (h : (A p).IsInvertible) (ha : ContDiffAt ℝ n A p) :
    ContDiffAt ℝ n (fun z => (A z).inverse) p :=
  h.contDiffAt_map_inverse.comp p ha

theorem solution_smooth {n : ℕ∞ω} (h : (A p).IsInvertible) (ha : ContDiffAt ℝ n A p)
    (hf : ContDiffAt ℝ n f p) :
    ContDiffAt ℝ n (fun z => (A z).inverse (f z)) p :=
  (inverse_smooth h ha).clm_apply hf

theorem inverse_differentiable (h : (A p).IsInvertible) (ha : DifferentiableAt ℝ A p) :
    DifferentiableAt ℝ (fun z => (A z).inverse) p :=
  (h.contDiffAt_map_inverse (n:=1)).differentiableAt one_ne_zero |>.comp p ha

/-- The full Fréchet derivative with a varying source and an arbitrary
normed parameter space. It is obtained by differentiating the equation. -/
theorem solution_fderiv (h : (A p).IsInvertible) (ha : HasFDerivAt A A' p)
    (hf : HasFDerivAt f f' p) :
    HasFDerivAt (fun z => (A z).inverse (f z))
      ((A p).inverse.comp (f' - A'.flip ((A p).inverse (f p)))) p := by
  let u := fun z => (A z).inverse (f z)
  have du : DifferentiableAt ℝ u p :=
    (inverse_differentiable h ha.differentiableAt).clm_apply hf.differentiableAt
  have e : (fun z => (A z) (u z)) =ᶠ[𝓝 p] f := by
    filter_upwards [eventually_invertible h ha.continuousAt] with z hz
    exact hz.self_apply_inverse _
  have eq := ((ha.clm_apply du.hasFDerivAt).congr_of_eventuallyEq e.symm).unique hf
  have key : f' - A'.flip (u p) = (A p).comp (fderiv ℝ u p) :=
    sub_eq_of_eq_add eq.symm
  change HasFDerivAt u ((A p).inverse.comp (f' - A'.flip (u p))) p
  rw [key,← ContinuousLinearMap.comp_assoc,h.inverse_comp_self,ContinuousLinearMap.id_comp]
  exact du.hasFDerivAt

/-- Uniform operator norm bound at any parameter with the prescribed constants. -/
theorem solution_fderiv_bound (h : (A p).IsInvertible) (ha : HasFDerivAt A A' p)
    (hf : HasFDerivAt f f' p) {M B : ℝ} (hm : ‖(A p).inverse‖ ≤ M) (hb : ‖A'‖ ≤ B) :
    ‖fderiv ℝ (fun z => (A z).inverse (f z)) p‖ ≤ M * (‖f'‖ + B * (M * ‖f p‖)) := by
  have hM := (norm_nonneg _).trans hm
  have hB := (norm_nonneg A').trans hb
  rw [(solution_fderiv h ha hf).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hm ?_ (norm_nonneg _) hM)
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  refine (A'.flip.le_opNorm _).trans ?_
  rw [ContinuousLinearMap.opNorm_flip]
  exact mul_le_mul hb ((A p).inverse.le_of_opNorm_le hm _) (norm_nonneg _) hB

end Parameters

section Curves
variable {A : ℝ → X →L[ℝ] Y} {f : ℝ → Y} {t : ℝ} {A' : X →L[ℝ] Y} {f' : Y}

/-- First variation of the inverse operator. -/
theorem inverse_deriv (h : (A t).IsInvertible) (ha : HasDerivAt A A' t) :
    HasDerivAt (fun z => (A z).inverse)
      (-((A t).inverse.comp (A'.comp (A t).inverse))) t := by
  let R := fun z => (A z).inverse
  have dr : DifferentiableAt ℝ R t := inverse_differentiable h ha.differentiableAt
  have e : (fun z => (A z).comp (R z)) =ᶠ[𝓝 t] (fun _ => ContinuousLinearMap.id ℝ Y) := by
    filter_upwards [eventually_invertible h ha.continuousAt] with z hz
    exact hz.self_comp_inverse
  have eq := ((ha.clm_comp dr.hasDerivAt).congr_of_eventuallyEq e.symm).unique
    (hasDerivAt_const _ _)
  have key : (A t).comp (deriv R t) = -(A'.comp (R t)) := eq_neg_of_add_eq_zero_right eq
  have r := congrArg (fun L : Y →L[ℝ] Y => (A t).inverse.comp L) key
  rw [← ContinuousLinearMap.comp_assoc,h.inverse_comp_self,ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_neg] at r
  have d := dr.hasDerivAt
  rw [r] at d
  exact d

theorem inverse_deriv_bound (h : (A t).IsInvertible) (ha : HasDerivAt A A' t)
    {M B : ℝ} (hm : ‖(A t).inverse‖ ≤ M) (hb : ‖A'‖ ≤ B) :
    ‖deriv (fun z => (A z).inverse) t‖ ≤ M * (B * M) := by
  rw [(inverse_deriv h ha).deriv,norm_neg]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hm ?_ (norm_nonneg _) ((norm_nonneg _).trans hm))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hb hm (norm_nonneg _) ((norm_nonneg A').trans hb))

theorem solution_deriv (h : (A t).IsInvertible) (ha : HasDerivAt A A' t)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun z => (A z).inverse (f z))
      ((A t).inverse (f' - A' ((A t).inverse (f t)))) t := by
  have d := (inverse_deriv h ha).clm_apply hf
  rw [neg_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,neg_add_eq_sub,← map_sub] at d
  exact d

theorem solution_deriv_bound (h : (A t).IsInvertible) (ha : HasDerivAt A A' t)
    (hf : HasDerivAt f f' t) {M B : ℝ} (hm : ‖(A t).inverse‖ ≤ M) (hb : ‖A'‖ ≤ B) :
    ‖deriv (fun z => (A z).inverse (f z)) t‖ ≤ M * (‖f'‖ + B * (M * ‖f t‖)) := by
  have hM := (norm_nonneg _).trans hm
  have hB := (norm_nonneg A').trans hb
  rw [(solution_deriv h ha hf).deriv]
  refine ((A t).inverse.le_of_opNorm_le hm _).trans (mul_le_mul_of_nonneg_left ?_ hM)
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  exact (A'.le_of_opNorm_le hb _).trans
    (mul_le_mul_of_nonneg_left ((A t).inverse.le_of_opNorm_le hm _) hB)

end Curves
end Ricci5.InverseVariation

