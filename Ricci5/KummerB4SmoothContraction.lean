import Ricci5.KummerB4SmoothJet
import Ricci5.KummerB4Nonlinear

/-! # Contractions and their differential expressions are smooth -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

omit [FiniteDimensional ℝ V] in
@[fun_prop] theorem smooth_Frame_trace (a : Frame V ι) {b : U → Sharp V} {C : U → Bi V V}
    (sb : ContDiff ℝ n b) (sC : ContDiff ℝ n C) :
    ContDiff ℝ n (fun p => Frame.trace a (b p) (C p)) := by
  unfold Frame.trace; exact ContDiff.sum (fun i _ => (sC.clm_apply contDiff_const).clm_apply (sb.clm_apply contDiff_const))

omit [FiniteDimensional ℝ V] in
@[fun_prop] theorem smooth_Frame_tr (a : Frame V ι) {L : U → Lin V V}
    (sL : ContDiff ℝ n L) :
    ContDiff ℝ n (fun p => Frame.tr a (L p)) := by
  unfold Frame.tr; apply ContDiff.sum; intros; fun_prop

omit [FiniteDimensional ℝ V] in
@[fun_prop] theorem smooth_derivInv {r : U → Sharp V} {M : U → Form V}
    (sr : ContDiff ℝ n r) (sM : ContDiff ℝ n M) :
    ContDiff ℝ n (fun p => derivInv (r p) (M p)) := by
  exact (sr.clm_comp (sM.clm_comp sr)).neg

@[fun_prop] theorem smooth_changeD {r : U → Sharp V} {T : U → Tri V ℝ} {H : U → Quad V ℝ}
    (sr : ContDiff ℝ n r) (sT : ContDiff ℝ n T) (sH : ContDiff ℝ n H) :
    ContDiff ℝ n (fun p => changeD (r p) (T p) (H p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [changeD_apply]; fun_prop

@[fun_prop] theorem smooth_curve {C : U → Bi V V} {D : U → Tri V V} {x : U → V}
    {y : U → V}
    (sC : ContDiff ℝ n C) (sD : ContDiff ℝ n D) (sx : ContDiff ℝ n x)
    (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => curve (C p) (D p) (x p) (y p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [curve_apply]; fun_prop

@[fun_prop] theorem smooth_riem {g : U → Jet V} {b : U → Sharp V} {x : U → V}
    {y : U → V}
    (sg : ContDiff ℝ n g) (sb : ContDiff ℝ n b) (sx : ContDiff ℝ n x)
    (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => riem (g p) (b p) (x p) (y p)) := by
  unfold riem; fun_prop

@[fun_prop] theorem smooth_ricci (a : Frame V ι) {g : U → Jet V} {b : U → Sharp V} {x : U → V}
    {y : U → V}
    (sg : ContDiff ℝ n g) (sb : ContDiff ℝ n b) (sx : ContDiff ℝ n x)
    (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => ricci a (g p) (b p) (x p) (y p)) := by
  unfold ricci; fun_prop

@[fun_prop] theorem smooth_vectorCov (a : Frame V ι) {r : U → Sharp V} {T : U → Tri V ℝ} {H : U → Quad V ℝ}
    {x : U → V}
    (sr : ContDiff ℝ n r) (sT : ContDiff ℝ n T) (sH : ContDiff ℝ n H)
    (sx : ContDiff ℝ n x) :
    ContDiff ℝ n (fun p => vectorCov a (r p) (T p) (H p) (x p)) := by
  unfold vectorCov; fun_prop

@[fun_prop] theorem smooth_terms (a : Frame V ι) {M : U → Form V} {r : U → Sharp V} {T : U → Tri V ℝ}
    {H : U → Quad V ℝ} {x : U → V} {y : U → V}
    (sM : ContDiff ℝ n M) (sr : ContDiff ℝ n r) (sT : ContDiff ℝ n T)
    (sH : ContDiff ℝ n H) (sx : ContDiff ℝ n x) (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => terms a (M p) (r p) (T p) (H p) (x p) (y p)) := by
  unfold terms; fun_prop

end Ricci5.Kummer.Residual
