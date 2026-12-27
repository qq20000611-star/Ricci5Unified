import Ricci5.CompactLocalHolder
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Bounded global jets of a compactly localized twice differentiable
coordinate potential, with a single Hölder bound for each derivative. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology Metric Function
open scoped NNReal BoundedContinuousFunction CompactlySupported
namespace Ricci5.Analysis
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private local instance : NormedAddCommGroup (X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private def compactBounded {F : Type*} [NormedAddCommGroup F] (f : X → F)
    (hc : Continuous f) (hs : HasCompactSupport f) : X →ᵇ F :=
  (⟨⟨f,hc⟩,hs⟩ : C_c(X,F)).toBoundedContinuousFunction

theorem bounded_jets_of_compact_potential {f : X → ℝ} (sm : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) {α : ℝ≥0} (h1 : α≤1)
    (hl : ∀ x, HolderNear (α:ℝ) (fderiv ℝ (fderiv ℝ f)) x) :
    ∃ (u : X →ᵇ ℝ) (du : X →ᵇ (X →L[ℝ] ℝ)) (H : X →ᵇ (X →L[ℝ] X →L[ℝ] ℝ)),
      (u : X → ℝ)=f ∧ (du : X → X →L[ℝ] ℝ)=fderiv ℝ f ∧
      (H : X → X →L[ℝ] X →L[ℝ] ℝ)=fderiv ℝ (fderiv ℝ f) ∧
      (∀ x, HasFDerivAt (u : X → ℝ) (du x) x) ∧
      (∀ x, HasFDerivAt (du : X → X →L[ℝ] ℝ) (H x) x) ∧
      ∃ K L : ℝ≥0, HolderWith K α (du : X → X →L[ℝ] ℝ) ∧
        HolderWith L α (H : X → X →L[ℝ] X →L[ℝ] ℝ) := by
  have df : ContDiff ℝ 1 (fderiv ℝ f) := sm.fderiv_right (by norm_num)
  have dh : Continuous (fderiv ℝ (fderiv ℝ f)) := (df.fderiv_right (m:=0) (by norm_num)).continuous
  have sf := hs.fderiv (𝕜:=ℝ)
  have sh := sf.fderiv (𝕜:=ℝ)
  obtain ⟨K,hK⟩ := holder_with_of_compact_support (α:=α) df.continuous sf
    (fun x => holderNear_of_c1 df.contDiffAt α.coe_nonneg (show (α:ℝ)≤1 from h1))
  obtain ⟨L,hL⟩ := holder_with_of_compact_support dh sh hl
  exact ⟨compactBounded f sm.continuous hs,compactBounded _ df.continuous sf,compactBounded _ dh sh,
    rfl,rfl,rfl,fun x => (sm.differentiable (by norm_num) x).hasFDerivAt,
    fun x => (df.differentiable (by norm_num) x).hasFDerivAt,K,L,hK,hL⟩

end Ricci5.Analysis
