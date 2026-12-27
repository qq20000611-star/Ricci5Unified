import Ricci5.KummerSchauderKernel
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Iterated partial derivatives in a relative scale and four spatial
coordinates. The head of the list denotes the outermost derivative. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder

def mixAxis : Option I → ℝ × E
  | none => (1, 0)
  | some j => (0, Pi.single j 1)

def mixD : List (Option I) → (ℝ × E → ℝ) → ℝ × E → ℝ
  | [], f => f
  | j :: l, f => fun z => fderiv ℝ (mixD l f) z (mixAxis j)

theorem mixD_germ {f g : ℝ × E → ℝ} {z : ℝ × E} (e : f =ᶠ[𝓝 z] g)
    (l : List (Option I)) : mixD l f z = mixD l g z := by
  induction l generalizing z with
  | nil => exact e.self_of_nhds
  | cons j l ih =>
    have h : mixD l f =ᶠ[𝓝 z] mixD l g :=
      (eventually_eventually_nhds.mpr e).mono fun _ he => ih he
    exact congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L (mixAxis j)) h.fderiv_eq

theorem mixD_const_mul (c : ℝ) (l : List (Option I)) (f : ℝ × E → ℝ) (z : ℝ × E) :
    mixD l (fun w => c * f w) z = c * mixD l f z := by
  induction l generalizing z with
  | nil => rfl
  | cons j l ih =>
    have h : mixD l (fun w => c * f w) = c • mixD l f := funext ih
    rw [mixD, mixD, h, fderiv_const_smul_field c]
    rfl

theorem mixD_smooth {f : ℝ × E → ℝ} {z : ℝ × E}
    (sm : ContDiffAt ℝ (⊤ : ℕ∞) f z) (l : List (Option I)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (mixD l f) z := by
  induction l with
  | nil => exact sm
  | cons j l ih =>
    rw [mixD]
    exact (ih.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiffAt_const

end Ricci5.Kummer.RealGeometry

