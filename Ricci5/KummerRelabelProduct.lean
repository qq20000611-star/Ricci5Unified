import Ricci5.KummerRelabelRestrict
import Ricci5.KummerFoliationStack
import Ricci5.KummerB4ProductBlocks

/-! # The spatial jet of the constant unit product -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Relabel

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {x : X} {t : ℝ} {F : Space X → Form (Space X)} {g : X → Form X}

open Foliation
def cylinder (g : X → Form X) := stack (g ∘ v)

omit [FiniteDimensional ℝ X] in
theorem project : Slice (v (X:=X)) v := ⟨v.continuous,by intros; rfl⟩

theorem cylinder_smooth (t : ℝ) (m : ContDiffAt ℝ 2 g x) :
    ContDiffAt ℝ 2 (cylinder g) (t,x) :=
  stack_smooth (m.comp (t,x) v.contDiff.contDiffAt)

theorem cylindrical (t : ℝ) (m : ContDiffAt ℝ 2 g x) :
    spatial (cylinder g) (t,x) = (spatial g x).product 1 := by
  have l : ContDiffAt ℝ 2 (g ∘ v) (t,x) := m.comp (t,x) v.contDiff.contDiffAt
  have e : g ∘ v =ᶠ[𝓝 (t,x)] ContinuousLinearMap.id ℝ (Form X) ∘ g ∘ v := .refl _ _
  change bundleJet _ _ = _
  apply jet_ext
  · intros; rfl
  · intro i j k
    rw [stack_deriv (l.differentiableAt (by norm_num)),embed_apply,
      once project (m.differentiableAt (by norm_num)) (l.differentiableAt (by norm_num)) e]
    rfl
  · intro i j k z
    rw [stack_second l,embed_apply,twice project m l e]
    rfl

end Ricci5.Relabel
