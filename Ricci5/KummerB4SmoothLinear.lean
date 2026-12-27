import Ricci5.KummerB4SmoothJet
import Ricci5.KummerB4Nonlinear
import Ricci5.KummerB4Regular

/-! # The trace and commutator terms in the Lichnerowicz expression -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

@[fun_prop] theorem smooth_linearSlot {H : U → Quad V ℝ} {x : U → V} {y : U → V}
    {z : U → V} {t : U → V}
    (sH : ContDiff ℝ n H) (sx : ContDiff ℝ n x) (sy : ContDiff ℝ n y)
    (sz : ContDiff ℝ n z) (st : ContDiff ℝ n t) :
    ContDiff ℝ n (fun p => linearSlot (H p) (x p) (y p) (z p) (t p)) := by
  unfold linearSlot; fun_prop

@[fun_prop] theorem smooth_rawLinear (a : Frame V ι) {H : U → Quad V ℝ} {r : U → Sharp V} {x : U → V}
    {y : U → V}
    (sH : ContDiff ℝ n H) (sr : ContDiff ℝ n r) (sx : ContDiff ℝ n x)
    (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => rawLinear a (H p) (r p) (x p) (y p)) := by
  unfold rawLinear; apply ContDiff.sum; intros; fun_prop

@[fun_prop] theorem smooth_principal (a : Frame V ι) {H : U → Quad V ℝ} {r : U → Sharp V} {x : U → V}
    {y : U → V}
    (sH : ContDiff ℝ n H) (sr : ContDiff ℝ n r) (sx : ContDiff ℝ n x)
    (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => principal a (H p) (r p) (x p) (y p)) := by
  unfold principal; fun_prop

@[fun_prop] theorem smooth_rough (a : Frame V ι) {g : U → Jet V} {b : U → Sharp V} {h : U → Jet V}
    {x : U → V} {y : U → V}
    (sg : ContDiff ℝ n g) (sb : ContDiff ℝ n b) (sh : ContDiff ℝ n h)
    (sx : ContDiff ℝ n x) (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => rough a (g p) (b p) (h p) (x p) (y p)) := by
  unfold rough; apply ContDiff.sum; intros; fun_prop

omit [FiniteDimensional ℝ V] in
@[fun_prop] theorem smooth_flatLap (a : Frame V ι) {b : U → Sharp V} {h : U → Jet V} {x : U → V}
    {y : U → V}
    (sb : ContDiff ℝ n b) (sh : ContDiff ℝ n h) (sx : ContDiff ℝ n x)
    (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => flatLap a (b p) (h p) (x p) (y p)) := by
  unfold flatLap; apply ContDiff.sum; intros; fun_prop

end Ricci5.Kummer.Residual
