import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! A parameter derivative of a scalar-indexed raising operator applied
to a varying field. The fixed evaluation map is linear, so the scalar
chain factor can be moved inside the field before evaluating. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : ℝ → Y →L[ℝ] Y} {φ : X → ℝ} {w : X → W} {v : X}

private theorem mixed_jet_smooth {b : ℝ} (ha : ContDiffAt ℝ (⊤ : ℕ∞) A b) (k : ℕ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (iteratedDeriv k A) b := by
  induction k with
  | zero => rwa [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

theorem mixed_raise_smooth (L : W →L[ℝ] Y)
    (ha : ContDiffAt ℝ (⊤ : ℕ∞) A (φ v)) (hp : ContDiffAt ℝ (⊤ : ℕ∞) φ v)
    (hw : ContDiffAt ℝ (⊤ : ℕ∞) w v) (k : ℕ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => iteratedDeriv k A (φ t) (L (w t))) v :=
  ((mixed_jet_smooth ha k).comp v hp).clm_apply (L.contDiff.contDiffAt.comp v hw)

theorem mixed_raise_step (L : W →L[ℝ] Y)
    (ha : ContDiffAt ℝ (⊤ : ℕ∞) A (φ v)) (hp : DifferentiableAt ℝ φ v)
    (hw : DifferentiableAt ℝ w v) (k : ℕ) (h : X) :
    fderiv ℝ (fun t => iteratedDeriv k A (φ t) (L (w t))) v h =
      iteratedDeriv (k+1) A (φ v) (L (fderiv ℝ φ v h • w v)) +
      iteratedDeriv k A (φ v) (L (fderiv ℝ w v h)) := by
  have da := ((mixed_jet_smooth ha k).differentiableAt (by simp)).hasFDerivAt.comp v
    hp.hasFDerivAt
  have dw := L.hasFDerivAt.comp v hw.hasFDerivAt
  have step := (da.clm_apply dw).fderiv
  simp only [Function.comp_def] at step
  rw [step]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,fderiv_eq_smul_deriv,smul_apply,
    iteratedDeriv_succ,map_smul,add_comm]

end Ricci5.Kummer.RealGeometry
