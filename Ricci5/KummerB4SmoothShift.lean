import Ricci5.KummerB4SmoothJet
import Ricci5.KummerB4Transport

/-! # Dependence of the transported frame on shear derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Shift_β {b : U → Shift X}
    (sb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun p => Shift.β (b p)) := by
  unfold Shift.β; fun_prop

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Shift_d {b : U → Shift X}
    (sb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun p => Shift.d (b p)) := by
  unfold Shift.d; fun_prop

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Shift_dd {b : U → Shift X}
    (sb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun p => Shift.dd (b p)) := by
  unfold Shift.dd; fun_prop

@[fun_prop] theorem smooth_Shift_J_linear {b : U → Shift X}
    (sb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun p => (b p).J.toContinuousLinearMap) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [ContinuousLinearEquiv.coe_coe,Shift.J,transport_apply]; fun_prop

@[fun_prop] theorem smooth_Shift_first {b : U → Shift X}
    (sb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun p => Shift.first (b p)) := by
  unfold Shift.first; fun_prop

@[fun_prop] theorem smooth_Shift_K {b : U → Shift X}
    (sb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun p => Shift.K (b p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [Shift.K_apply]; fun_prop

@[fun_prop] theorem smooth_Shift_second {b : U → Shift X}
    (sb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun p => Shift.second (b p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [Shift.second_apply,Shift.J,transport_apply]; fun_prop

@[fun_prop] theorem smooth_Shift_normal {b : U → Shift X}
    (sb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun p => Shift.normal (b p)) := by
  unfold Shift.normal
  refine ContDiff.prodMk contDiff_const ?_
  apply ContDiff.prodMk
  · repeat' (apply contDiff_clm_apply_iff.mpr; intro)
    simp only [bundle2_apply]; fun_prop
  · repeat' (apply contDiff_clm_apply_iff.mpr; intro)
    simp only [bundle3_apply]; fun_prop

end Ricci5.Kummer.Residual
