import Ricci5.KummerCoframeIsometry

/-! # First and second derivatives under a smooth substitution -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Osculate

open Kummer.Residual
variable {U V W E : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h k : U → V} {g f : V → W} {p : U} {x : V}

structure Contact (h k : U → V) (p : U) : Prop where
  left : ContDiffAt ℝ 2 h p
  right : ContDiffAt ℝ 2 k p
  zero : h p = k p
  one : fderiv ℝ h p = fderiv ℝ k p
  two : fderiv ℝ (fderiv ℝ h) p = fderiv ℝ (fderiv ℝ k) p

theorem chain (a : ContDiffAt ℝ 2 h p) (b : ContDiffAt ℝ 2 g (h p)) (x y : U) :
    fderiv ℝ (fderiv ℝ (g ∘ h)) p x y =
      fderiv ℝ g (h p) (fderiv ℝ (fderiv ℝ h) p x y) +
        fderiv ℝ (fderiv ℝ g) (h p) (fderiv ℝ h p x) (fderiv ℝ h p y) := by
  have e : fderiv ℝ (g ∘ h) =ᶠ[𝓝 p]
      fun t => (fderiv ℝ g (h t)).comp (fderiv ℝ h t) := by
    filter_upwards [a.eventually (by simp),a.continuousAt.eventually (b.eventually (by simp))]
      with t l r using fderiv_comp t (r.differentiableAt (by norm_num))
        (l.differentiableAt (by norm_num))
  have u := ((b.fderiv_right (m:=1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.comp p (a.differentiableAt (by norm_num)).hasFDerivAt
  have w := u.clm_comp ((a.fderiv_right (m:=1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt
  rw [e.fderiv_eq]
  exact congrArg (fun A : Bi U W => A x y) w.fderiv

end Ricci5.Osculate
