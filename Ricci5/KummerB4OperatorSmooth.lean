import Ricci5.KummerB4ModifiedSmooth
import Ricci5.KummerB4SmoothVelocity
import Ricci5.KummerB4SmoothSplit
import Ricci5.KummerB4Evolution

/-! # Polynomial dependence of the reduced operator on its slots -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

@[fun_prop] theorem smooth_Shift_operator (a : Frame (Space X) ι) {b : U → Shift X} {k : U → ℝ} {h : U → Jet (Space X)}
    {r : U → Sharp (Space X)} {g : U → Jet (Space X)} {b₁ : U → Sharp (Space X)}
    {M : U → Form (Space X)} {F : U → X} {c : U → X}
    {dc : U → Lin (Space X) X} {u : U → Space X} {du : U → Lin (Space X) (Space X)}
    {x : U → Space X} {y : U → Space X}
    (sb : ContDiff ℝ n b) (sk : ContDiff ℝ n k) (sh : ContDiff ℝ n h)
    (sr : ContDiff ℝ n r) (sg : ContDiff ℝ n g) (sb₁ : ContDiff ℝ n b₁)
    (sM : ContDiff ℝ n M) (sF : ContDiff ℝ n F) (sc : ContDiff ℝ n c)
    (sdc : ContDiff ℝ n dc) (su : ContDiff ℝ n u) (sdu : ContDiff ℝ n du)
    (sx : ContDiff ℝ n x) (sy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun p => Shift.operator (b p) a (k p) (h p) (r p) (g p) (b₁ p) (M p) (F p) (c p) (dc p)
      (u p) (du p) (x p) (y p)) := by
  unfold Shift.operator lie; fun_prop

end Ricci5.Kummer.Residual
