import Ricci5.KummerTips
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Contracting a parameter derivative with a fixed unit direction
preserves the bound for the difference of two jets. The contraction
acts on the difference before taking the operator norm. -/
namespace Ricci5.Kummer.RealGeometry

variable {f g : (Tip → ℝ) → ℝ} {u h : Tip → ℝ}

theorem directional_jet_le (df : ContDiffAt ℝ (⊤ : ℕ∞) f u) (hh : ‖h‖ ≤ 1) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun v => fderiv ℝ f v h) u‖ ≤
      ‖iteratedFDeriv ℝ (n+1) f u‖ := by
  have sf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) u := df.fderiv_right (by simp)
  refine (norm_iteratedFDeriv_clm_apply_const sf (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_of_le_one_left (norm_nonneg _) hh

theorem directional_oscillation_le (df : ContDiffAt ℝ (⊤ : ℕ∞) f u)
    (dg : ContDiffAt ℝ (⊤ : ℕ∞) g u) (hh : ‖h‖ ≤ 1) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun v => fderiv ℝ f v h) u -
      iteratedFDeriv ℝ n (fun v => fderiv ℝ g v h) u‖ ≤
    ‖iteratedFDeriv ℝ (n+1) f u - iteratedFDeriv ℝ (n+1) g u‖ := by
  have sf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) u := df.fderiv_right (by simp)
  have sg : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ g) u := dg.fderiv_right (by simp)
  have vf : ContDiffAt ℝ n (fun v => fderiv ℝ f v h) u :=
    (sf.clm_apply contDiffAt_const).of_le (by simp)
  have vg : ContDiffAt ℝ n (fun v => fderiv ℝ g v h) u :=
    (sg.clm_apply contDiffAt_const).of_le (by simp)
  rw [← iteratedFDeriv_sub_apply vf vg]
  refine (norm_iteratedFDeriv_clm_apply_const (c:=h) (n:=n) (sf.sub sg) (by simp)).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hh).trans ?_
  change ‖iteratedFDeriv ℝ n (fderiv ℝ f - fderiv ℝ g) u‖ ≤ _
  rw [iteratedFDeriv_sub_apply (i:=n) (sf.of_le (by simp)) (sg.of_le (by simp))]
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, ← dist_eq_norm]
  exact ((continuousMultilinearCurryRightEquiv' ℝ n (Tip → ℝ) ℝ).symm.isometry.dist_eq _ _).ge

end Ricci5.Kummer.RealGeometry
