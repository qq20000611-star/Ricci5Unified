import Ricci5.KummerB4SmoothLinear
import Ricci5.KummerB4SmoothContraction

/-! # Smooth dependence for the Laplacian and remaining polynomial terms -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

@[fun_prop] theorem smooth_rmAct (a : Frame V ι) {g : U → Jet V} {b : U → Sharp V} {h : U → Jet V}
    {x : U → V} {y : U → V}
    (sg : ContDiff ℝ n g) (sb : ContDiff ℝ n b) (sh : ContDiff ℝ n h)
    (sx : ContDiff ℝ n x) (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => rmAct a (g p) (b p) (h p) (x p) (y p)) := by
  unfold rmAct; apply ContDiff.sum; intros; fun_prop

@[fun_prop] theorem smooth_lich (a : Frame V ι) {g : U → Jet V} {b : U → Sharp V} {h : U → Jet V}
    {x : U → V} {y : U → V}
    (sg : ContDiff ℝ n g) (sb : ContDiff ℝ n b) (sh : ContDiff ℝ n h)
    (sx : ContDiff ℝ n x) (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => lich a (g p) (b p) (h p) (x p) (y p)) := by
  unfold lich; fun_prop

@[fun_prop] theorem smooth_quadratic (a : Frame V ι) {T : U → Tri V ℝ} {M : U → Form V} {r : U → Sharp V}
    {x : U → V} {y : U → V}
    (sT : ContDiff ℝ n T) (sM : ContDiff ℝ n M) (sr : ContDiff ℝ n r)
    (sx : ContDiff ℝ n x) (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => quadratic a (T p) (M p) (r p) (x p) (y p)) := by
  unfold quadratic; fun_prop

@[fun_prop] theorem smooth_regularQ (a : Frame V ι) {M : U → Form V} {b : U → Sharp V} {h : U → Jet V}
    {k : U → ℝ} {r : U → Sharp V} {x : U → V}
    {y : U → V}
    (sM : ContDiff ℝ n M) (sb : ContDiff ℝ n b) (sh : ContDiff ℝ n h)
    (sk : ContDiff ℝ n k) (sr : ContDiff ℝ n r) (sx : ContDiff ℝ n x)
    (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => regularQ a (M p) (b p) (h p) (k p) (r p) (x p) (y p)) := by
  unfold regularQ; fun_prop

omit [FiniteDimensional ℝ V] in
@[fun_prop] theorem smooth_lieLinear {g : U → Jet V} {x : U → V} {L : U → Lin V V}
    {y : U → V} {z : U → V}
    (sg : ContDiff ℝ n g) (sx : ContDiff ℝ n x) (sL : ContDiff ℝ n L)
    (sy : ContDiff ℝ n y) (sz : ContDiff ℝ n z) :
    ContDiff ℝ n (fun p => lie (g p) (x p) (L p) (y p) (z p)) := by
  simp only [lie]; fun_prop

end Ricci5.Kummer.Residual
