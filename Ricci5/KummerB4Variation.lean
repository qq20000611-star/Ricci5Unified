import Ricci5.KummerB4SplitTrace
import Ricci5.KummerB4Inverse

/-! # Differentiating the material derivative using only transverse columns of the shift Hessian -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

variable {w : ℝ → Shift X} {g : ℝ → Jet (Space X)} {v : Space X}

structure Variation (w : ℝ → Shift X) (g : ℝ → Jet (Space X)) (v : Space X) : Prop where
  metric : HasDerivAt (fun r => (g r).val) ((g 0).d v) 0
  gradient : HasDerivAt (fun r => (g r).d) ((g 0).dd v) 0
  drift : HasDerivAt (fun r => (w r).β) ((w 0).d v) 0
  vertical : HasDerivAt (fun r => (w r).d.comp up) (((w 0).dd v).comp up) 0

namespace Variation
variable (e : Variation w g v)
include e

omit [FiniteDimensional ℝ X] in
theorem material (x : X) {y : ℝ → X} {dy : X} (d : HasDerivAt y dy 0) :
    HasDerivAt (fun r => (w r).flow (g r) x (y r))
      ((w 0).flowD (g 0) v x (y 0) + (w 0).flow (g 0) x dy) 0 := by
  have n := (hasDerivAt_const (0:ℝ) (axis : Space X)).sub
    (up.hasFDerivAt.comp_hasDerivAt 0 e.drift)
  have d₁ := up.hasFDerivAt.comp_hasDerivAt 0 (evald e.vertical x)
  have d₂ := up.hasFDerivAt.comp_hasDerivAt 0 (e.vertical.clm_apply d)
  have yy := up.hasFDerivAt.comp_hasDerivAt 0 d
  have res := (((evald (e.gradient.clm_apply n) (up x)).clm_apply yy).sub
    ((e.metric.clm_apply d₁).clm_apply yy)).sub ((evald e.metric (up x)).clm_apply d₂)
  convert res using 1
  · rfl
  simp only [Shift.flowD,Shift.flow,Shift.n,Function.comp_apply,Pi.sub_apply,
    ContinuousLinearMap.comp_apply,map_add,add_apply,zero_sub,map_neg,neg_apply]
  ring

end Variation

end Ricci5.Kummer.Residual
