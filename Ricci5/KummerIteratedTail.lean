import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Differentiating a local identity for the last directional
derivative along the remaining directions. -/
open Filter Topology
namespace Ricci5.Kummer.RealGeometry

theorem iterated_tail_sum {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g f h : X → Y} {x : X} {n : ℕ}
    (d : Fin (n+1) → X) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hh : ContDiffAt ℝ (⊤ : ℕ∞) h x)
    (eq : (fun v => fderiv ℝ g v (d (Fin.last n))) =ᶠ[𝓝 x] f + h) :
    iteratedFDeriv ℝ (n+1) g x d =
      iteratedFDeriv ℝ n f x (Fin.init d) + iteratedFDeriv ℝ n h x (Fin.init d) := by
  let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y (d (Fin.last n))
  have sm : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ g) x := hg.fderiv_right (by simp)
  have e := (eq.iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds
  change iteratedFDeriv ℝ n (ev ∘ fderiv ℝ g) x = iteratedFDeriv ℝ n (f + h) x at e
  rw [ev.iteratedFDeriv_comp_left sm (by simp),
    iteratedFDeriv_add_apply (hf.of_le (by simp)) (hh.of_le (by simp))] at e
  rw [iteratedFDeriv_succ_apply_right]
  exact congrArg (fun L => L (Fin.init d)) e

end Ricci5.Kummer.RealGeometry
