import Ricci5.KummerRibbonPull

/-! # Invariance of the full baseline residual in moving transverse coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ribbon

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X W E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : X} {p : Spin × X} {u : Stroke} {b : Spin} {H : Sheet X} {K : Sheet W}
    {ψ : Spin × X → W} {f : Spin × X → E}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ W]

namespace Covers
variable (a : Covers H K ψ (u.value,x))
include a

theorem free (m : H.Sound u.value x) (n : K.Sound u.value (ψ (u.value,x)))
    (A : X ≃L[ℝ] W) (j : Frame (Space X) ι) (k : Frame (Space W) κ) (y z : Space X) :
    (H.input u x).free j y z =
      (K.input u (ψ (u.value,x))).free k (ferry ψ (u.value,x) y) (ferry ψ (u.value,x) z) := by
  rw [free_eq m,free_eq n,material_pull a m.regular n.regular]
  have r : ContDiffAt ℝ 2 (raw K u) (walk ψ u (0,x)) := by
    rw [walk_centre]; exact raw_smooth n.regular
  have s : (spatial (raw K u) (walk ψ u (0,x))).Metric (inverse K u (ψ (u.value,x))) := by
    rw [walk_centre]; exact raw_metric n
  have g := contraction_read ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr A) j k a.walk_smooth
    r a.raw_pull (raw_smooth m.regular) s (raw_metric m)
  rw [g,a.along_shear,a.along_shear,walk_centre]

end Covers

end Ricci5.Ribbon
