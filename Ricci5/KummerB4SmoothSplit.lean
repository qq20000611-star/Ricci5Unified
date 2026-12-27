import Ricci5.KummerB4SmoothShift
import Ricci5.KummerB4SmoothSlots

/-! # Smoothness of the split two-jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

@[fun_prop] theorem smooth_Shift_split {b : U → Shift X} {g : U → Jet (Space X)}
    (sb : ContDiff ℝ n b) (sg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => Shift.split (b p) (g p)) := by
  unfold Shift.split; fun_prop

@[fun_prop] theorem smooth_Shift_coord {b : U → Shift X} {g : U → Jet (Space X)}
    (sb : ContDiff ℝ n b) (sg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => Shift.coord (b p) (g p)) := by
  unfold Shift.coord
  apply smooth_LinearJet_act _ sg
  unfold Shift.raw
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · repeat' (apply contDiff_clm_apply_iff.mpr; intro)
    simp only [shear_apply]; fun_prop
  · repeat' (apply contDiff_clm_apply_iff.mpr; intro)
    simp only [bundle2_apply]; fun_prop
  · repeat' (apply contDiff_clm_apply_iff.mpr; intro)
    simp only [bundle3_apply]; fun_prop

end Ricci5.Kummer.Residual
