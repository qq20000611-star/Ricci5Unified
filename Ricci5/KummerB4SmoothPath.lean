import Ricci5.KummerB4Physical
import Ricci5.KummerB4SmoothSplit

/-! # Smooth dependence on the coefficient and all path slots -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Coefficient_s {B : U → Coefficient X P} {u : U → Low P}
    (sB : ContDiff ℝ n B) (su : ContDiff ℝ n u) :
    ContDiff ℝ n (fun p => Coefficient.s (B p) (u p)) := by
  unfold Coefficient.s Coefficient.val; fun_prop

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Coefficient_c {B : U → Coefficient X P} {u : U → Low P}
    (sB : ContDiff ℝ n B) (su : ContDiff ℝ n u) :
    ContDiff ℝ n (fun p => Coefficient.c (B p) (u p)) := by
  unfold Coefficient.c Coefficient.val; fun_prop

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Coefficient_st {B : U → Coefficient X P} {u : U → Low P} {v : U → High P}
    (sB : ContDiff ℝ n B) (su : ContDiff ℝ n u) (sv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun p => Coefficient.st (B p) (u p) (v p)) := by
  unfold Coefficient.st Coefficient.dt Coefficient.val; fun_prop

@[fun_prop] theorem smooth_Coefficient_ds {B : U → Coefficient X P} {u : U → Low P}
    (sB : ContDiff ℝ n B) (su : ContDiff ℝ n u) :
    ContDiff ℝ n (fun p => Coefficient.ds (B p) (u p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [Coefficient.ds,bundle_apply,Coefficient.val,Coefficient.d]; fun_prop

@[fun_prop] theorem smooth_Coefficient_dc {B : U → Coefficient X P} {u : U → Low P} {v : U → High P}
    (sB : ContDiff ℝ n B) (su : ContDiff ℝ n u) (sv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun p => Coefficient.dc (B p) (u p) (v p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [Coefficient.dc,bundle_apply,Coefficient.val,Coefficient.d]; fun_prop

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Coefficient_mixed {B : U → Coefficient X P} {u : U → Low P}
    (sB : ContDiff ℝ n B) (su : ContDiff ℝ n u) :
    ContDiff ℝ n (fun p => Coefficient.mixed (B p) (u p)) := by
  unfold Coefficient.mixed Coefficient.dt Coefficient.d; fun_prop

@[fun_prop] theorem smooth_Coefficient_shift {B : U → Coefficient X P} {u : U → Low P} {v : U → High P}
    (sB : ContDiff ℝ n B) (su : ContDiff ℝ n u) (sv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun p => Coefficient.shift (B p) (u p) (v p)) := by
  unfold Coefficient.shift
  apply ContDiff.prodMk (by fun_prop)
  apply ContDiff.prodMk (by fun_prop)
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [bundle2_apply,Coefficient.dd,Coefficient.d,Coefficient.val]
  fun_prop
end Weak

end Ricci5.Kummer.Residual
