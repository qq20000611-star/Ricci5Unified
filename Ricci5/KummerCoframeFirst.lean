import Ricci5.KummerCoframeCore

/-! # First variation of the matrix of scalar products -/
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

namespace Basic
variable (b : Basic F R g h p)
include b

theorem first (x y z : V) :
    fderiv ℝ h p x y z =
      fderiv ℝ g (F p) (fderiv ℝ F p x) (lift F R p y) (lift F R p z) +
      g (F p) (fderiv ℝ (lift F R) p x y) (lift F R p z) +
      g (F p) (lift F R p y) (fderiv ℝ (lift F R) p x z) := by
  have u := line (b.source.differentiableAt (by norm_num)) x
  have d := line (b.smooth.differentiableAt one_ne_zero) x
  have v := along_comp (b.base.differentiableAt (by norm_num))
    (b.target.differentiableAt (by norm_num)) x
  have r := (v.clm_apply (evald d y)).clm_apply (evald d z)
  have eq : (fun t => h (ray p x t) y z) =ᶠ[𝓝 0]
      fun t => g (F (ray p x t)) (lift F R (ray p x t) y) (lift F R (ray p x t) z) :=
    ((ray_tendsto p x).eventually b.metric).mono fun _ k => k y z
  simpa only [ray_zero,add_apply] using!
    ((evald (evald u y) z).congr_of_eventuallyEq eq.symm).unique r

end Basic

end Ricci5.Coframe
