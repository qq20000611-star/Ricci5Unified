import Ricci5.KummerB4SmoothOperators
import Ricci5.KummerB4Remainder
import Ricci5.KummerB4Homogeneous

/-! # Full weighted Hölder bound for the quadratic spatial error -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

@[fun_prop] theorem smooth_spatialError {a : Frame V ι} {g h : U → Jet V}
    {b r : U → Sharp V} {M : U → Form V} {k : U → ℝ} {x y : U → V}
    (sg : ContDiff ℝ n g) (sb : ContDiff ℝ n b) (sM : ContDiff ℝ n M)
    (sr : ContDiff ℝ n r) (sk : ContDiff ℝ n k) (sh : ContDiff ℝ n h)
    (sx : ContDiff ℝ n x) (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => spatialError a (g p) (b p) (M p) (r p) (k p) (h p) (x p) (y p)) := by
  unfold spatialError
  fun_prop

theorem higher_degree (a : Frame V ι) (x y : V) : Homogeneous 2 (higher a x y) where
  smooth := by unfold higher; fun_prop
  scale D h s := spatialError_smul _ _ _ _ _ _ _ _ _ _

end Ricci5.Kummer.Residual
