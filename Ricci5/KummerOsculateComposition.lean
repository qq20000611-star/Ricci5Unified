import Ricci5.KummerOsculateJet

/-! # Composition of osculating maps -/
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

namespace Contact

theorem compose (a : Contact h k p) (b : Contact g f (h p)) :
    Contact (g ∘ h) (f ∘ k) p := by
  have v : ContDiffAt ℝ 2 f (k p) := a.zero ▸ b.right
  refine ⟨b.left.comp p a.left,v.comp p a.right,b.zero.trans (congrArg f a.zero),?_,?_⟩
  · rw [fderiv_comp p (b.left.differentiableAt (by norm_num))
      (a.left.differentiableAt (by norm_num)),fderiv_comp p (v.differentiableAt (by norm_num))
      (a.right.differentiableAt (by norm_num)),b.one,a.zero,a.one]
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  rw [chain a.left b.left,chain a.right v,b.one,b.two,a.one,a.two,a.zero]

theorem same (h : ContDiffAt ℝ 2 f x) : Contact f f x := ⟨h,h,rfl,rfl,rfl⟩

theorem post (a : Contact h k p) (b : ContDiffAt ℝ 2 g (h p)) :
    Contact (g ∘ h) (g ∘ k) p := a.compose (same b)

theorem pre (b : Contact g f (h p)) (a : ContDiffAt ℝ 2 h p) :
    Contact (g ∘ h) (f ∘ h) p := (same a).compose b

theorem first_linear {L : V →L[ℝ] W} (d : ContDiffAt ℝ 2 h p) (x : U) :
    fderiv ℝ (L ∘ h) p x = L (fderiv ℝ h p x) := by
  rw [fderiv_comp p L.differentiableAt (d.differentiableAt (by norm_num)),
    L.hasFDerivAt.fderiv]
  rfl

theorem second_linear {L : V →L[ℝ] W} (d : ContDiffAt ℝ 2 h p) (x y : U) :
    fderiv ℝ (fderiv ℝ (L ∘ h)) p x y = L (fderiv ℝ (fderiv ℝ h) p x y) := by
  have r : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  rw [chain d L.contDiff.contDiffAt,r]
  simp

end Contact

end Ricci5.Osculate
