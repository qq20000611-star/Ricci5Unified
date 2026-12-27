import Ricci5.KummerBoltScalarRadial

/-! # Strict subharmonicity of the bolt exhaustion in the affine product coordinates -/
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

def roof (p : Space4) := fibreSquare (encode.symm p)

variable [FlatShape]
theorem smooth : ContDiff ℝ 2 roof := EHMaximum.fibreSquare_smooth.comp encode.symm.contDiff

theorem radius (m : x ∈ chart 1) : roof (spherical false 1 x) = Kato.radial quartic x := by
  simp only [roof,spherical,BoltFrame.mapped,Function.comp_apply,encode.symm_apply_apply,
    BoltFrame.point_north,Kato.radial,quartic]
  have u := EHBolt.euler_radius_sq one_pos m
  rw [one_pow,radiusSq_square] at u
  exact u

variable (h : Mark.Band V) (l : PeriodFrame.magnitude V = (1:ℝ)^2)
include h l

theorem bound (b : Frame Space4 ι) (x : Space4) :
    16 ≤ lap b (BoltFrame.metric V) (BoltFrame.sharp V) roof x := by
  have e := CovariantScalar.continuous b (BoltFrame.metric_regular h) smooth
  refine determine (isClosed_le (continuous_const (y:=(16:ℝ))) e) ?_ x
  intro y a
  have p := transport b ((BoltFrame.spherical_smooth one_pos a false).of_le (by simp))
    smooth.contDiffAt (BoltFrame.metric_regular h _) (Spatial.regular_EH one_pos a)
    (BoltFrame.metric_jet one_pos a h l false) rfl rfl
  have q : roof ∘ spherical false 1 =ᶠ[𝓝 y] Kato.radial quartic :=
    ((isOpen_chart _).eventually_mem a).mono fun _ z => radius z
  rw [CovariantScalar.congr _ _ _ q] at p
  exact (lower b a).trans_eq p

end Ricci5.BoltScalar
