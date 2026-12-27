import Ricci5.KummerB4Covariant
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Smooth dependence on metric and connection slots -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

omit [FiniteDimensional ℝ V] in
@[fun_prop] theorem smooth_Jet_val {g : U → Jet V}
    (sg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => Jet.val (g p)) := by
  unfold Jet.val; fun_prop

omit [FiniteDimensional ℝ V] in
@[fun_prop] theorem smooth_Jet_d {g : U → Jet V}
    (sg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => Jet.d (g p)) := by
  unfold Jet.d; fun_prop

omit [FiniteDimensional ℝ V] in
@[fun_prop] theorem smooth_Jet_dd {g : U → Jet V}
    (sg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => Jet.dd (g p)) := by
  unfold Jet.dd; fun_prop

@[fun_prop] theorem smooth_koszul {A : U → Tri V ℝ}
    (sA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun p => koszul (A p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [koszul_apply]; fun_prop

@[fun_prop] theorem smooth_christ {b : U → Sharp V} {A : U → Tri V ℝ}
    (sb : ContDiff ℝ n b) (sA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun p => christ (b p) (A p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [christ_apply]; fun_prop

@[fun_prop] theorem smooth_dc {b : U → Sharp V} {g : U → Jet V}
    (sb : ContDiff ℝ n b) (sg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => dc (b p) (g p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [dc_apply]; fun_prop

@[fun_prop] theorem smooth_grad {C : U → Bi V V} {h : U → Jet V}
    (sC : ContDiff ℝ n C) (sh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun p => grad (C p) (h p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [grad_apply]; fun_prop

@[fun_prop] theorem smooth_gradD {C : U → Bi V V} {D : U → Tri V V} {h : U → Jet V}
    (sC : ContDiff ℝ n C) (sD : ContDiff ℝ n D) (sh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun p => gradD (C p) (D p) (h p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [gradD_apply]; fun_prop

@[fun_prop] theorem smooth_action {C : U → Bi V V} {A : U → Tri V ℝ}
    (sC : ContDiff ℝ n C) (sA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun p => action (C p) (A p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [action,bundle4_apply]; fun_prop

@[fun_prop] theorem smooth_hess {C : U → Bi V V} {D : U → Tri V V} {h : U → Jet V}
    (sC : ContDiff ℝ n C) (sD : ContDiff ℝ n D) (sh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun p => hess (C p) (D p) (h p)) := by
  unfold hess; fun_prop

end Ricci5.Kummer.Residual
