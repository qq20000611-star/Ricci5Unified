import Ricci5.KummerB4SmoothContraction

/-! # Smoothness of the normalized coordinate correction -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

@[fun_prop] theorem smooth_vector (a : Frame V ι) {f : U → Jet V} {r : U → Sharp V} {g : U → Jet V}
    {b : U → Sharp V}
    (sf : ContDiff ℝ n f) (sr : ContDiff ℝ n r) (sg : ContDiff ℝ n g)
    (sb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun p => vector a (f p) (r p) (g p) (b p)) := by
  unfold vector; fun_prop

@[fun_prop] theorem smooth_vectorD (a : Frame V ι) {f : U → Jet V} {r : U → Sharp V} {g : U → Jet V}
    {b : U → Sharp V} {x : U → V}
    (sf : ContDiff ℝ n f) (sr : ContDiff ℝ n r) (sg : ContDiff ℝ n g)
    (sb : ContDiff ℝ n b) (sx : ContDiff ℝ n x) :
    ContDiff ℝ n (fun p => vectorD a (f p) (r p) (g p) (b p) (x p)) := by
  unfold vectorD; fun_prop

@[fun_prop] theorem smooth_modified (a : Frame V ι) {f : U → Jet V} {r : U → Sharp V} {g : U → Jet V}
    {b : U → Sharp V} {x : U → V} {y : U → V}
    (sf : ContDiff ℝ n f) (sr : ContDiff ℝ n r) (sg : ContDiff ℝ n g)
    (sb : ContDiff ℝ n b) (sx : ContDiff ℝ n x) (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => modified a (f p) (r p) (g p) (b p) (x p) (y p)) := by
  unfold modified lie; fun_prop

end Ricci5.Kummer.Residual
