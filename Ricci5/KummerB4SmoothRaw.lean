import Ricci5.KummerB4SmoothPath
import Ricci5.KummerB4SharpSmooth
import Ricci5.KummerB4RawSmooth

/-! # Raw jets at fixed regularization parameter -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

@[fun_prop] theorem smooth_Coefficient_raw {B : U → Coefficient X P} {u : U → Low P} {v : U → High P}
    {r : U → Raw (Space X)}
    (sB : ContDiff ℝ n B) (su : ContDiff ℝ n u) (sv : ContDiff ℝ n v)
    (sr : ContDiff ℝ n r) :
    ContDiff ℝ n (fun p => Coefficient.raw (B p) (u p) (v p) (r p)) := by
  simp only [Coefficient.raw,Raw.back,Raw.refInv,Raw.g,Raw.b,Raw.dt,Raw.k,Raw.u,Raw.du]
  fun_prop
end Weak

end Ricci5.Kummer.Residual
