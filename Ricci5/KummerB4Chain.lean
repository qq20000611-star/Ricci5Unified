import Ricci5.KummerB4Derivatives
import Ricci5.KummerB4Change

/-! # Chain rules at an arbitrary regular point of a spatial coordinate change -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : V → V} {g h : V → Form V} {p : V}

theorem along_comp {u : V → E} (a : DifferentiableAt ℝ φ p)
    (b : DifferentiableAt ℝ u (φ p)) (v : V) :
    HasDerivAt (fun r => u (φ (ray p v r))) (fderiv ℝ u (φ p) (fderiv ℝ φ p v)) 0 := by
  have h := b.hasFDerivAt
  conv at h => arg 3; rw [←ray_zero p v]
  exact h.comp_hasDerivAt 0 (line a v)

def second (φ : V → V) := fderiv ℝ (fderiv ℝ φ)
def third (φ : V → V) := fderiv ℝ (second φ)

theorem third_right (c : ContDiffAt ℝ 3 φ p) (x y z : V) :
    third φ p x y z = third φ p x z y := by
  have h : ContDiffAt ℝ 2 (fderiv ℝ φ) p := c.fderiv_right (by norm_num)
  have k : ContDiffAt ℝ 1 (second φ) p := h.fderiv_right (by norm_num)
  have d := line (k.differentiableAt one_ne_zero) x
  have eq : (fun r => second φ (ray p x r) y z) =ᶠ[𝓝 0]
      fun r => second φ (ray p x r) z y := by
    filter_upwards [(ray_tendsto p x).eventually (c.eventually (by simp))] with r hr
    exact hr.isSymmSndFDerivAt (by norm_num) y z
  exact ((evald (evald d y) z).congr_of_eventuallyEq eq.symm).unique (evald (evald d z) y)

def change (c : ContDiffAt ℝ 3 φ p) (J : V ≃L[ℝ] V)
    (_ : J.toContinuousLinearMap = fderiv ℝ φ p) : Change V where
  J := J
  K := second φ p
  T := third φ p
  sym := c.isSymmSndFDerivAt (by norm_num)
  sym₁ t x y := congrArg (fun A : Lin V V => A y) ((show ContDiffAt ℝ 2 (fderiv ℝ φ) p from c.fderiv_right (by norm_num)).isSymmSndFDerivAt (by norm_num) t x)
  sym₂ := third_right c

def Pullback (φ : V → V) (g h : V → Form V) (p : V) :=
  ∀ᶠ q in 𝓝 p, ∀ y z, h q y z = g (φ q) (fderiv ℝ φ q y) (fderiv ℝ φ q z)

theorem Pullback.first (e : Pullback φ g h p)
    (c : ContDiffAt ℝ 3 φ p) (a : ContDiffAt ℝ 2 g (φ p)) (b : ContDiffAt ℝ 2 h p)
    (x y z : V) :
    fderiv ℝ h p x y z =
      fderiv ℝ g (φ p) (fderiv ℝ φ p x) (fderiv ℝ φ p y) (fderiv ℝ φ p z) +
      g (φ p) (second φ p x y) (fderiv ℝ φ p z) +
      g (φ p) (fderiv ℝ φ p y) (second φ p x z) := by
  have u := line (b.differentiableAt (by norm_num)) x
  have hc : ContDiffAt ℝ 2 (fderiv ℝ φ) p := c.fderiv_right (by norm_num)
  have d := line (hc.differentiableAt (by norm_num)) x
  have v := along_comp (c.differentiableAt (by norm_num)) (a.differentiableAt (by norm_num)) x
  have r := (v.clm_apply (evald d y)).clm_apply (evald d z)
  have eq : (fun t => h (ray p x t) y z) =ᶠ[𝓝 0]
      fun t => g (φ (ray p x t)) (fderiv ℝ φ (ray p x t) y) (fderiv ℝ φ (ray p x t) z) :=
    ((ray_tendsto p x).eventually e).mono fun _ k => k y z
  simpa only [ray_zero,add_apply] using! ((evald (evald u y) z).congr_of_eventuallyEq eq.symm).unique r

end Ricci5.Kummer.Residual
