import Ricci5.KummerB4SmoothJet
import Ricci5.KummerB4Slots

/-! # Smooth frame action on variable tensor data -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

omit [FiniteDimensional ℝ V] in
@[fun_prop] theorem smooth_LinearJet_A {l : U → LinearJet V}
    (sl : ContDiff ℝ n l) :
    ContDiff ℝ n (fun p => LinearJet.A (l p)) := by
  unfold LinearJet.A; fun_prop

omit [FiniteDimensional ℝ V] in
@[fun_prop] theorem smooth_LinearJet_B {l : U → LinearJet V}
    (sl : ContDiff ℝ n l) :
    ContDiff ℝ n (fun p => LinearJet.B (l p)) := by
  unfold LinearJet.B; fun_prop

omit [FiniteDimensional ℝ V] in
@[fun_prop] theorem smooth_LinearJet_C {l : U → LinearJet V}
    (sl : ContDiff ℝ n l) :
    ContDiff ℝ n (fun p => LinearJet.C (l p)) := by
  unfold LinearJet.C; fun_prop

@[fun_prop] theorem smooth_Jet_along {g : U → Jet V} {L : U → Lin V V} {C : U → Bi V V}
    (sg : ContDiff ℝ n g) (sL : ContDiff ℝ n L) (sC : ContDiff ℝ n C) :
    ContDiff ℝ n (fun p => Jet.along (g p) (L p) (C p)) := by
  unfold Jet.along
  refine (smooth_Jet_val sg).prodMk (ContDiff.prodMk ?_ ?_)
  · exact (smooth_Jet_d sg).clm_comp sL
  · repeat' (apply contDiff_clm_apply_iff.mpr; intro)
    simp only [bundle2_apply]; fun_prop

@[fun_prop] theorem smooth_LinearJet_value {l : U → LinearJet V} {g : U → Jet V}
    (sl : ContDiff ℝ n l) (sg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => LinearJet.value (l p) (g p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [LinearJet.value,bundle2_apply]; fun_prop

@[fun_prop] theorem smooth_LinearJet_first {l : U → LinearJet V} {g : U → Jet V}
    (sl : ContDiff ℝ n l) (sg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => LinearJet.first (l p) (g p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [LinearJet.first,bundle3_apply]; fun_prop

@[fun_prop] theorem smooth_LinearJet_second {l : U → LinearJet V} {g : U → Jet V}
    (sl : ContDiff ℝ n l) (sg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => LinearJet.second (l p) (g p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [LinearJet.second,bundle4_apply]; fun_prop

@[fun_prop] theorem smooth_LinearJet_act {l : U → LinearJet V} {g : U → Jet V}
    (sl : ContDiff ℝ n l) (sg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => LinearJet.act (l p) (g p)) := by
  unfold LinearJet.act; fun_prop

end Ricci5.Kummer.Residual
