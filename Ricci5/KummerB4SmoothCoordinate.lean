import Ricci5.KummerB4SmoothRaw
import Ricci5.KummerB4OperatorSmooth

/-! # Continuity of the combined expression before the high derivatives are evaluated -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

@[fun_prop] theorem smooth_Coefficient_splitValue (a : Frame (Space X) ι) {B : U → Coefficient X P} {u : U → Low P} {r : U → Raw (Space X)}
    {x : U → Space X} {y : U → Space X}
    (sB : ContDiff ℝ n B) (su : ContDiff ℝ n u) (sr : ContDiff ℝ n r)
    (sx : ContDiff ℝ n x) (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => Coefficient.splitValue (B p) (u p) (r p) a (x p) (y p)) := by
  unfold Coefficient.splitValue Raw.back Raw.refInv Raw.g Raw.b Raw.dt Raw.k Raw.u Raw.du
  fun_prop

@[fun_prop] theorem smooth_Coefficient_coord (a : Frame (Space X) ι) {B : U → Coefficient X P} {u : U → Low P} {r : U → Raw (Space X)}
    {x : U → Space X} {y : U → Space X}
    (sB : ContDiff ℝ n B) (su : ContDiff ℝ n u) (sr : ContDiff ℝ n r)
    (sx : ContDiff ℝ n x) (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => Coefficient.coord (B p) (u p) (r p) a (x p) (y p)) := by
  unfold Coefficient.coord; fun_prop
end Weak

end Ricci5.Kummer.Residual
