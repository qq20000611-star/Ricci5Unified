import Ricci5.KummerBoltScalarDivergence

/-! # A lower bound for the Laplacian of the fourth power of the Euler radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltScalar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.Residual EguchiHanson EguchiHanson.AngularForms
open BoltFrame (encode spherical)
open Spatial (standard)
variable {x y z p : Space4} {q : C2} {d : Bool} {V : ALE.Spin}
    {a t r u : ℝ} {ι : Type*} [Fintype ι] {b : Frame Space4 ι}

open CovariantScalar
open EguchiHanson.AngularForms.FrameJet
open Spatial (G B)
def quartic (r : ℝ) := r^4-1
def slope (r : ℝ) := 4*r^3

theorem rate (r : ℝ) : HasDerivAt quartic (slope r) r := by
  refine (((hasDerivAt_id' r).pow 4).sub_const 1).congr_deriv ?_
  norm_num [slope]

theorem dd (r : ℝ) : HasDerivAt slope (12*r^2) r := by
  refine (((hasDerivAt_id' r).pow 3).const_mul (4:ℝ)).congr_deriv ?_
  norm_num
  ring

theorem grad (m : x ∈ chart 1) :
    Kato.grad (Kato.radial quartic) =ᶠ[𝓝 x] Kato.axial (Kato.raised slope) := by
  filter_upwards [(isOpen_chart _).eventually_mem m] with y l
  exact Kato.radial_gradient l (rate _)

theorem compute (b : Frame Space4 ι) (m : x ∈ chart 1) :
    lap b (G 1) (B 1) (Kato.radial quartic) x =
    24*(x 0)^2 - 8/(x 0)^2 := by
  have d : ContDiff ℝ 2 (Kato.radial quartic) := by unfold Kato.radial quartic; fun_prop
  rw [divergence_lap b m d.contDiffAt]
  have e : divergence 1 (Kato.grad (Kato.radial quartic)) x =
      divergence 1 (Kato.axial (Kato.raised slope)) x := by
    apply Finset.sum_congr rfl
    intro i _
    have g := (grad m).fun_comp (fun y : Space4 => y i)
    rw [vecNabla,vecNabla,Pi.add_apply,Pi.add_apply,dir,dir,(grad m).eq_of_nhds]
    exact congrArg (fun A : Space4 →L[ℝ] ℝ => A (frameDirection 1 x i) + _)
      (g.fderiv_eq (𝕜:=ℝ))
  rw [e,Kato.radial_div m (dd _)]
  have u := zero_lt_one.trans m.1
  unfold Kato.lap slope
  field_simp
  ring

theorem lower (b : Frame Space4 ι) (m : x ∈ chart 1) :
    16 ≤ lap b (G 1) (B 1) (Kato.radial quartic) x := by
  rw [compute b m]
  have l := one_le_pow₀ m.1.le (n:=2)
  linarith [div_le_self (by norm_num : (0:ℝ)≤8) l]

end Ricci5.BoltScalar
