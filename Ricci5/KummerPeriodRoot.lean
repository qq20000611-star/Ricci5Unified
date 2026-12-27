import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp

/-! Smooth normalization of a perturbed intersection matrix.  The same
local branch at the identity is used to undo the change of period labels. -/
noncomputable section
open Matrix Filter Set Topology
open scoped Matrix.Norms.Operator
namespace Ricci5.Kummer.PeriodChart
set_option backward.isDefEq.respectTransparency false
local notation "ω" => (⊤ : WithTop ℕ∞)
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private def polynomial (A : Mat) := A + (1/2 : ℝ) • (A*A)

@[simp] private theorem poly_zero : polynomial 0 = 0 := by simp [polynomial]

private theorem smooth_poly : ContDiff ℝ ω polynomial := by
  unfold polynomial
  fun_prop

private abbrev ident := ContinuousLinearEquiv.refl ℝ Mat

private theorem dpoly : HasFDerivAt polynomial ident.toContinuousLinearMap 0 := by
  have h := hasFDerivAt_id (𝕜:=ℝ) (0 : Mat)
  have h2 : HasFDerivAt (fun A : Mat => A*A) (0 : Mat →L[ℝ] Mat) 0 := by
    simpa using! h.mul' h
  simpa only [smul_zero,add_zero] using! h.add (h2.const_smul (1/2 : ℝ))

private def branch : Mat → Mat :=
  smooth_poly.contDiffAt.localInverse (f':=ident) dpoly (by simp)

@[simp] private theorem branch_zero : branch 0 = 0 := by
  simpa [branch] using! smooth_poly.contDiffAt.localInverse_apply_image
    (f':=ident) dpoly (by simp)

private theorem branch_smooth : ContDiffAt ℝ ω branch 0 := by
  simpa only [poly_zero] using!
    smooth_poly.contDiffAt.to_localInverse (f':=ident) dpoly (by simp)

private theorem right : ∀ᶠ X in 𝓝 (0:Mat), polynomial (branch X) = X := by
  simpa only [poly_zero] using!
    (smooth_poly.contDiffAt.hasStrictFDerivAt' dpoly (by simp)).eventually_right_inverse (f':=ident)

private theorem left : ∀ᶠ X in 𝓝 (0:Mat), branch (polynomial X) = X :=
  (smooth_poly.contDiffAt.hasStrictFDerivAt' dpoly (by simp)).eventually_left_inverse (f':=ident)

def root (X : Mat) := 1 + branch ((1/2:ℝ) • X)
def frame (X : Mat) := (root X)⁻¹

@[simp] theorem root_zero : root 0 = 1 := by simp [root]
@[simp] theorem frame_zero : frame 0 = 1 := by simp [frame]

theorem root_smooth : ContDiffAt ℝ ω root 0 := by
  have h : ContDiffAt ℝ ω branch ((1/2:ℝ) • (0:Mat)) := by simpa using branch_smooth
  exact contDiffAt_const.add (h.comp (0:Mat) (by fun_prop))

theorem inv_smooth {A : Mat} (h : IsUnit A) : ContDiffAt ℝ ω (fun B : Mat => B⁻¹) A := by
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact contDiffAt_ringInverse ℝ h.unit

theorem frame_smooth : ContDiffAt ℝ ω frame 0 :=
  (inv_smooth (A:=root 0) (by simp)).comp 0 root_smooth

private theorem square_formula (A : Mat) :
    (1/2:ℝ) • (A*A-1) = polynomial (A-1) := by
  unfold polynomial
  rw [show (A-1)*(A-1) = A*A-A-A+1 by noncomm_ring]
  module

theorem root_square : ∀ᶠ X in 𝓝 (0:Mat), root X * root X = 1 + X := by
  have ht : Tendsto (fun X : Mat => (1/2:ℝ) • X) (𝓝 0) (𝓝 0) := by
    simpa using! (((by fun_prop) :
      Continuous (fun X : Mat => (1/2:ℝ) • X)).tendsto 0)
  filter_upwards [ht.eventually right] with X hx
  have e := square_formula (root X)
  rw [root,add_sub_cancel_left, hx] at e
  have hh := smul_right_injective Mat (by norm_num : (1/2:ℝ) ≠ 0) e
  exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)

theorem square_root : ∀ᶠ A in 𝓝 (1:Mat), root (A*A-1) = A := by
  have ht : Tendsto (fun A : Mat => A-1) (𝓝 1) (𝓝 0) := by
    simpa using! ((continuous_id.sub continuous_const : Continuous (fun A : Mat => A-1)).tendsto 1)
  filter_upwards [ht.eventually left] with A h
  rw [root,square_formula,h,add_sub_cancel]

theorem root_symmetry : ∀ᶠ X in 𝓝 (0:Mat), Xᵀ = X → (root X)ᵀ = root X := by
  have ht : Tendsto (fun X => (root X)ᵀ) (𝓝 0) (𝓝 1) := by
    have h := (continuous_id.matrix_transpose (m:=Fin 3) (n:=Fin 3) (R:=ℝ)).continuousAt
      (x:=root 0)
    simpa using! (h.comp root_smooth.continuousAt).tendsto
  filter_upwards [ht.eventually square_root,root_square] with X h e
  intro hx
  rw [← transpose_mul,e,transpose_add,transpose_one,hx,add_sub_cancel_left] at h
  exact h.symm

theorem frame_normalization : ∀ᶠ X in 𝓝 (0:Mat), Xᵀ = X →
    (frame X)ᵀ = frame X ∧ frame X * (1+X) * (frame X)ᵀ = 1 ∧
    frame (-(frame X * X * (frame X)ᵀ)) * frame X = 1 := by
  have ht : Tendsto frame (𝓝 0) (𝓝 1) := by simpa using frame_smooth.continuousAt.tendsto
  have hu : ∀ᶠ X in 𝓝 (0:Mat), IsUnit (root X) :=
    root_smooth.continuousAt.eventually (Units.isOpen.eventually_mem (by simp))
  filter_upwards [hu,root_square,root_symmetry,ht.eventually square_root] with X u e hs hb
  intro hx
  have sym : (frame X)ᵀ = frame X := by rw [frame,transpose_nonsing_inv,hs hx]
  have d := (root X).isUnit_iff_isUnit_det.mp u
  have l : frame X * root X = 1 := Matrix.nonsing_inv_mul _ d
  have r : root X * frame X = 1 := Matrix.mul_nonsing_inv _ d
  have norm : frame X * (1+X) * (frame X)ᵀ = 1 := by
    rw [sym,← e,←mul_assoc,l,one_mul,r]
  refine ⟨sym,norm,?_⟩
  have inv : -(frame X * X * (frame X)ᵀ) = frame X * frame X - 1 := by
    rw [mul_add,mul_one,add_mul,sym] at norm
    rw [sym,←norm]
    abel
  rw [inv]
  change (root (frame X * frame X - 1))⁻¹ * frame X = 1
  rw [hb,Matrix.inv_eq_left_inv r]
  exact r


/-- A smooth factor for the frame displacement at zero. -/
def factor (X : Mat) := -((root X + 1)⁻¹ * frame X)

private theorem plus_unit : IsUnit (root 0 + 1) := by
  rw [root_zero,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  simp only [Matrix.det_fin_three,Matrix.add_apply,Matrix.one_apply]
  norm_num

theorem factor_smooth : ContDiffAt ℝ ω factor 0 :=
  (((inv_smooth plus_unit).comp 0 (root_smooth.add contDiffAt_const)).mul frame_smooth).neg

theorem frame_difference : ∀ᶠ X in 𝓝 (0:Mat), frame X - 1 = X * factor X := by
  have hu : ∀ᶠ X in 𝓝 (0:Mat), IsUnit (root X) :=
    root_smooth.continuousAt.eventually (Units.isOpen.eventually_mem (by simp))
  have hv : ∀ᶠ X in 𝓝 (0:Mat), IsUnit (root X + 1) :=
    (root_smooth.continuousAt.add continuousAt_const).eventually
      (Units.isOpen.eventually_mem plus_unit)
  filter_upwards [hu,hv,root_square] with X u v h
  have l : root X * frame X = 1 :=
    Matrix.mul_nonsing_inv _ ((root X).isUnit_iff_isUnit_det.mp u)
  have r : (root X + 1) * (root X + 1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((root X + 1).isUnit_iff_isUnit_det.mp v)
  have d : X * (root X + 1)⁻¹ = root X - 1 := by
    have e : X = (root X - 1)*(root X + 1) := by
      rw [sub_mul,mul_add,h,mul_one,one_mul]
      abel
    exact (congrArg (fun A => A * (root X + 1)⁻¹) e).trans (by rw [mul_assoc,r,mul_one])
  rw [factor,mul_neg,←mul_assoc,d,sub_mul,l,one_mul,neg_sub]

end Ricci5.Kummer.PeriodChart
