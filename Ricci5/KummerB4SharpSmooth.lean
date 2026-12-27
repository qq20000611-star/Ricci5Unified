import Ricci5.KummerB4SmoothVelocity
import Ricci5.KummerB4Isometry

/-! # Smooth coordinate inverse metric and time derivative of the shear -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

@[fun_prop] theorem smooth_Shift_sharp {b : U → Shift X} {r : U → Sharp (Space X)}
    (sb : ContDiff ℝ n b) (sr : ContDiff ℝ n r) :
    ContDiff ℝ n (fun p => Shift.sharp (b p) (r p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [Shift.sharp,dualMove,bundle_apply,ContinuousLinearEquiv.symm_symm]
  change ContDiff ℝ n (fun p => (b p).J.toContinuousLinearMap ((r p) (_)))
  fun_prop

@[fun_prop] theorem smooth_Shift_rate {b : U → Shift X} {g : U → Jet (Space X)} {M : U → Form (Space X)}
    {F : U → X}
    (sb : ContDiff ℝ n b) (sg : ContDiff ℝ n g) (sM : ContDiff ℝ n M)
    (sF : ContDiff ℝ n F) :
    ContDiff ℝ n (fun p => Shift.rate (b p) (g p) (M p) (F p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [Shift.rate_apply]; fun_prop

end Ricci5.Kummer.Residual
