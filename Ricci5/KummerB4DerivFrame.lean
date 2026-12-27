import Ricci5.KummerB4Derivatives
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Recovering derivatives of multilinear coefficients from their components -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type*} [Fintype ι]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open ContinuousLinearMap

theorem recover (a : Frame V ι) (f : Lin V E) :
    (∑ i, (a.l i).smulRight (f (a.e i))) = f := by
  apply ContinuousLinearMap.ext
  intro x
  simpa only [sum_apply,smulRight_apply,map_sum,map_smul] using congrArg f (a.expand x)

theorem derive (a : Frame V ι) {f : ℝ → Lin V E} {d : Lin V E} {s : ℝ}
    (e : ∀ x, HasDerivAt (fun t => f t x) (d x) s) : HasDerivAt f d s := by
  have k (i) := (smulRightL ℝ V E (a.l i)).hasFDerivAt.comp_hasDerivAt s (e (a.e i))
  have p : HasDerivAt (fun t => ∑ i, (a.l i).smulRight (f t (a.e i)))
      (∑ i, (a.l i).smulRight (d (a.e i))) s :=
    HasDerivAt.fun_sum (fun i _ => k i)
  simpa only [recover] using p
end Weak

end Ricci5.Kummer.Residual
