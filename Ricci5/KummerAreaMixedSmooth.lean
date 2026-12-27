import Ricci5.KummerMixedPartial
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Freeze the chart label when taking mixed area and spatial partials.
At each step a partial Fréchet derivative in a second variable is
evaluated on a fixed direction. This preserves joint smoothness. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open Schauder

theorem profile_mix_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : (ℝ × X) × E → ℝ} {w : (ℝ × X) × E}
    (sm : ContDiffAt ℝ (⊤ : ℕ∞) G w) (l : List (Option I)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (ℝ × X) × E =>
      mixD l (fun v => G ((v.1,z.1.2),v.2)) (z.1.1,z.2)) w := by
  induction l with
  | nil => exact sm
  | cons j l ih =>
    let f := fun (z : (ℝ × X) × E) => mixD l (fun v => G ((v.1,z.1.2),v.2))
    let q := fun z : (ℝ × X) × E => (z.1.1,z.2)
    let T := fun u : ((ℝ × X) × E) × (ℝ × E) => ((u.2.1,u.1.1.2),u.2.2)
    have dq : ContDiffAt ℝ (⊤ : ℕ∞) q w := by unfold q; fun_prop
    have dT : ContDiffAt ℝ (⊤ : ℕ∞) T (w,q w) := by unfold T; fun_prop
    have joint : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry f) (w,q w) :=
      by
        have ind : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => f z (q z)) (T (w,q w)) := ih
        have comp := ind.comp (w,q w) dT
        exact comp
    exact (joint.fderiv (m:=(⊤ : ℕ∞)) dq (by simp)).clm_apply contDiffAt_const

end Ricci5.Kummer.RealGeometry
