import Ricci5.ChartDifferenceQuotient
import Ricci5.KummerSchauderCoefficients

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Translation differences of bounded jets. The zeroth norm and the
Hölder seminorm cost one derivative but have no inverse step-size loss. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric
open scoped NNReal BoundedContinuousFunction
namespace Ricci5.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def boundedIncrement (f : E →ᵇ F) (v : E) (r : ℝ) : E →ᵇ F :=
  r⁻¹ • (f.compContinuous ⟨fun x => x+r • v,continuous_id.add continuous_const⟩-f)

theorem boundedIncrement_apply (f : E →ᵇ F) (v : E) (r : ℝ) (x : E) :
    boundedIncrement f v r x=r⁻¹ • (f (x+r • v)-f x) := rfl

theorem boundedIncrement_deriv (f : E →ᵇ F) (D : E →ᵇ (E →L[ℝ] F)) (v : E) (r : ℝ)
    (h : ∀ x, HasFDerivAt (f : E → F) (D x) x) (x : E) :
    HasFDerivAt ((boundedIncrement f v r) : E → F) (boundedIncrement D v r x) x := by
  exact (((hasFDerivAt_comp_add_right (r • v)).mpr (h (x+r • v))).sub (h x)).const_smul _

theorem boundedIncrement_norm (f : E →ᵇ F) (D : E →ᵇ (E →L[ℝ] F)) (v : E) {r : ℝ} (hr : r≠0)
    (h : ∀ x, HasFDerivAt (f : E → F) (D x) x) :
    ‖boundedIncrement f v r‖≤‖D‖*‖v‖ := by
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro x
  have bv := (convex_univ (𝕜:=ℝ) (E:=E)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (h x).hasFDerivWithinAt) (fun x _ => D.norm_coe_le_norm x)
    (Set.mem_univ x) (Set.mem_univ (x+r • v))
  simp only [add_sub_cancel_left] at bv
  rw [boundedIncrement_apply,norm_smul,norm_inv]
  have scaled := mul_le_mul_of_nonneg_left bv (inv_nonneg.mpr (norm_nonneg r))
  rw [norm_smul] at scaled
  calc
    _ ≤ _ := scaled
    _ = _ := by field_simp [norm_ne_zero_iff.mpr hr]

theorem holder_of_metric_bound {G : Type*} [PseudoMetricSpace G] {f : E → G} {K α : ℝ≥0}
    (h : ∀ x y, dist (f x) (f y)≤(K:ℝ)*dist x y^(α:ℝ)) : HolderWith K α f := by
  intro x y
  rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ←ENNReal.coe_mul,ENNReal.coe_le_coe,←NNReal.coe_le_coe]
  simpa only [coe_nndist,NNReal.coe_mul,NNReal.coe_rpow] using h x y

theorem boundedIncrement_holder (f : E →ᵇ F) (D : E →ᵇ (E →L[ℝ] F)) (v : E) {r : ℝ} (hr : r≠0)
    {K α : ℝ≥0} (h : ∀ x, HasFDerivAt (f : E → F) (D x) x) (hd : HolderWith K α (D : E → E →L[ℝ] F)) :
    HolderWith (K*‖v‖₊) α ((boundedIncrement f v r) : E → F) := by
  apply holder_of_metric_bound
  intro x y
  have hl (z : E) : fderiv ℝ (f : E → F) z=D z := (h z).fderiv
  have hj (z : E) (_ : z∈(univ:Set E)) (w : E) (_ : w∈(univ:Set E)) :
      ‖fderiv ℝ (f : E → F) z-fderiv ℝ (f : E → F) w‖≤(K:ℝ)*dist z w^(α:ℝ) := by
    rw [hl,hl,←dist_eq_norm]; exact hd.dist_le z w
  have b := quotient_oscillation (convex_univ (𝕜:=ℝ) (E:=E)) (fun z _ => (h z).differentiableAt) hj
    x y v hr (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)
  rw [dist_eq_norm,boundedIncrement_apply,boundedIncrement_apply,NNReal.coe_mul,coe_nnnorm]
  exact b.trans_eq (by ring)

theorem boundedIncrement_holder_each (f : E →ᵇ F) (v : E) (r : ℝ) {K α : ℝ≥0} (h : HolderWith K α (f : E → F)) :
    ∃ C : ℝ≥0, HolderWith C α ((boundedIncrement f v r) : E → F) := by
  refine ⟨‖r⁻¹‖₊*(K+K),holder_of_metric_bound fun x y => ?_⟩
  have p := h.dist_le (x+r • v) (y+r • v)
  have q := h.dist_le x y
  rw [dist_add_right] at p
  rw [dist_eq_norm] at p q
  rw [dist_eq_norm,boundedIncrement_apply,boundedIncrement_apply,←smul_sub,norm_smul,
    NNReal.coe_mul,NNReal.coe_add,coe_nnnorm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ = ‖(f (x+r • v)-f (y+r • v))-(f x-f y)‖ := congrArg norm (by abel)
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add p q)
    _ = _ := by ring

end Ricci5.Analysis
