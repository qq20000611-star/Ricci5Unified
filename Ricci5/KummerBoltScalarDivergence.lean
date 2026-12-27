import Ricci5.KummerBoltScalarRicci
import Ricci5.KummerCovariantScalarLap

/-! # The scalar connection Laplacian in the orthonormal Euler frame -/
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
open Spatial (basis C G B orth)
open Matrix
variable {f : Space4 → ℝ}

theorem derivative (m : x ∈ chart 1) (d : ContDiffAt ℝ 2 f x) (i : Fin 4) :
    dir 1 i (fun y => Kato.grad f y i) x =
    fderiv ℝ (fderiv ℝ f) x (basis 1 i x) (basis 1 i x) +
      fderiv ℝ f x (fderiv ℝ (basis 1 i) x (basis 1 i x)) := by
  have q : ContDiffAt ℝ 1 (fderiv ℝ f) x := d.fderiv_right (by norm_num)
  have n : DifferentiableAt ℝ (basis 1 i) x := direction_diff one_pos m i
  have e := ((q.differentiableAt one_ne_zero).hasFDerivAt.clm_apply n.hasFDerivAt).fderiv
  rw [add_comm]
  exact DFunLike.congr_fun e (basis 1 i x)

theorem row (m : x ∈ chart 1) (d : ContDiffAt ℝ 2 f x) (i : Fin 4) :
    vecNabla 1 (Kato.grad f) i x i =
    hess0 (G 1) (B 1) f x (basis 1 i x) (basis 1 i x) := by
  have j := congrArg (fderiv ℝ f x) (Spatial.connection one_pos m i i)
  simp only [map_add,map_sum,map_smul,smul_eq_mul] at j
  have l : (frameConnection 1 (x 0) i *ᵥ Kato.grad f x) i =
      - ∑ k, frameConnection 1 (x 0) i k i * fderiv ℝ f x (basis 1 k x) := by
    rw [←Finset.sum_neg_distrib,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl; intro k _
    have u := congrArg (fun A : Mat4 => A k i) (frame_skew 1 (x 0) i)
    change frameConnection 1 (x 0) i i k = -frameConnection 1 (x 0) i k i at u
    rw [u,neg_mul]
    rfl
  rw [vecNabla,Pi.add_apply,derivative m d i,l,hess0]
  unfold C at j
  linarith

theorem divergence_lap (b : Frame Space4 ι) (m : x ∈ chart 1) (d : ContDiffAt ℝ 2 f x) :
    lap b (G 1) (B 1) f x = divergence 1 (Kato.grad f) x := by
  rw [independent b (orth one_pos m)]
  simp only [lap,Spatial.raise one_pos m,divergence,row m d]
  rfl

end Ricci5.BoltScalar
