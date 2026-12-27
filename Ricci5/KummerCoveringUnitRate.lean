import Ricci5.KummerCoveringRadial
import Ricci5.KummerBoltScalarBarrier

/-! # Euler calculation for the radius of the unit cap -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.Residual EguchiHanson EguchiHanson.AngularForms
open BoltFrame (encode spherical)
open CovariantScalar
open EguchiHanson.AngularForms.FrameJet
open Spatial (G B)
variable {x y z p : Space4} {q : C2} {d : Bool} {V : ALE.Spin}
    {ι : Type*} [Fintype ι] {b : Frame Space4 ι}

theorem gradient_radius (m : x ∈ chart 1) :
    Kato.grad (Kato.radial id) =ᶠ[𝓝 x] Kato.axial (Kato.raised (fun _ => 1)) := by
  filter_upwards [(isOpen_chart _).eventually_mem m] with y l
  exact Kato.radial_gradient l (hasDerivAt_id _)

theorem rate_unit (b : Frame Space4 ι) (m : x ∈ chart 1) :
    3 / x 0 ≤ lap b (G 1) (B 1) (Kato.radial id) x := by
  have d : ContDiff ℝ 2 (Kato.radial id) := by unfold Kato.radial; fun_prop
  rw [BoltScalar.divergence_lap b m d.contDiffAt]
  have e : divergence 1 (Kato.grad (Kato.radial id)) x =
      divergence 1 (Kato.axial (Kato.raised (fun _ => 1))) x := by
    apply Finset.sum_congr rfl
    intro i _
    have g := (gradient_radius m).fun_comp (fun y : Space4 => y i)
    rw [vecNabla,vecNabla,Pi.add_apply,Pi.add_apply,dir,dir,(gradient_radius m).eq_of_nhds]
    exact congrArg (fun A : Space4 →L[ℝ] ℝ => A (frameDirection 1 x i) + _)
      (g.fderiv_eq (𝕜:=ℝ))
  rw [e,Kato.radial_div m (hasDerivAt_const _ (1:ℝ))]

  have u := zero_lt_one.trans m.1
  simp only [Kato.lap,mul_zero,zero_add,mul_one]
  exact le_add_of_nonneg_right (by positivity)

end Ricci5.Covering
