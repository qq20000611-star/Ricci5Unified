import Ricci5.KummerCoframeLower

/-! # Recovering the full derivative of the moving frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Coframe

open Kummer.Residual
open Pencil (Positive)
variable {V W E I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] {p x y z : V} {g h : V → Form V} {F : V → V} {R S : V → Lin V V}

variable [FiniteDimensional ℝ V]

def covector (F : V → V) (R : V → Lin V V) (g : V → Form V) (t x y : V) :=
  (g (F t) (fderiv ℝ (lift F R) t (R t x) y)).comp (lift F R t)

namespace Basic
variable (b : Basic F R g h p)
include b

theorem onto : Function.Surjective (lift F R p) := by
  apply LinearMap.surjective_of_injective (f:=(lift F R p).toLinearMap)
  intro x y e
  change lift F R p x = lift F R p y at e
  by_contra h₀
  have k := b.positive _ (sub_ne_zero.mpr h₀)
  rw [b.metric.self_of_nhds,map_sub,e,sub_self,map_zero] at k
  exact k.false

theorem raise (x y : V) : fderiv ℝ (lift F R) p (R p x) y =
    lift F R p ((h p).inverse (covector F R g p x y)) := by
  obtain ⟨w,q⟩ := b.onto (fderiv ℝ (lift F R) p (R p x) y)
  have d : covector F R g p x y = h p w := by
    apply ContinuousLinearMap.ext
    intro v
    rw [b.metric.self_of_nhds,q]
    rfl
  rw [d,b.positive.dual.1,q]

end Basic

namespace Adapted
variable (b : Adapted F R S g h p)
include b

theorem directional (a : Frame V I) (x y : V) :
    ContDiffAt ℝ 1 (fun t => fderiv ℝ (lift F R) t (R t x) y) p := by
  have d : ContDiffAt ℝ 1 (fun t => covector F R g t x y) p :=
    linear a fun v => b.lowered x y v
  have e := (b.positive.dual.smooth 1).comp p (b.source.of_le (by norm_num))
  apply (b.toBasic.smooth.clm_apply (e.clm_apply d)).congr_of_eventuallyEq
  exact b.toBasic.near.mono fun _ h => h.raise x y

theorem smooth (a : Frame V I) : ContDiffAt ℝ 2 (lift F R) p := by
  apply twice (b.toBasic.near.mono fun _ h => h.smooth.differentiableAt one_ne_zero)
  have e : ContDiffAt ℝ 1 (fun t => (fderiv ℝ (lift F R) t).comp (R t)) p :=
    linear a fun x => linear a fun y => b.directional a x y
  apply (e.clm_comp b.inverse).congr_of_eventuallyEq
  filter_upwards [b.right] with t l
  exact ContinuousLinearMap.ext fun x => by
    simp only [ContinuousLinearMap.comp_apply,l]

end Adapted

end Ricci5.Coframe
