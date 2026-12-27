import Ricci5.KummerMarkBody

/-! # The derivative of the far marking is the angular velocity on the flat cover -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Kummer.Residual (ray line ray_zero ray_tendsto)
variable [FlatShape]

omit [FlatShape] in
theorem rotate_quat (q : ℍ) (x : C2) : quat (rotate q x) = q * quat x := quat.apply_symm_apply _

namespace Band
variable (h : Band v)
include h
theorem arm_inner (e : flatNorm x < magnitude v) (w : Spin) :
    arm v w x = 0 := by
  have l := (ALE.regular.area h.1).continuousAt
  have a : (fun p => go p x) =ᶠ[𝓝 v] fun _ => x := by
    filter_upwards [h.nearby,l.eventually (lt_mem_nhds e)] with p s k using
      (s.inner k).1.eq_of_nhds
  rw [arm,a.fderiv_eq]; simp

theorem rotation (e : 2*magnitude v < flatNorm x) (w : Spin) :
    arm v w x = rotate (lift v) (ALE.orbit (spin v w) x) := by
  let Q := PeriodFrame.lift ∘ ray v w
  have g : DifferentiableAt ℝ Q 0 := (line
    ((lift_smoothAt h.1).differentiableAt (by simp)) w).differentiableAt
  have t := ray_tendsto v w
  have n : ∀ᶠ s in 𝓝 (0:ℝ), Quaternion.normSq (Q s) = 1 :=
    (t.eventually h.nearby).mono (fun _ d => d.unit)
  have l : ContinuousAt (fun p => 2*magnitude p) v := continuousAt_const.mul (ALE.regular.area h.1).continuousAt
  have a : (fun t => quat (go (ray v w t) x)) =ᶠ[𝓝 0] fun t => Q t * quat x := by
    filter_upwards [t.eventually h.nearby,t.eventually (l.eventually (gt_mem_nhds e))] with p s k
    rw [(s.outer k).1.eq_of_nhds,rotate_quat]
    rfl
  apply quat.injective
  have o := ALE.orbit_rate g n x
  change lift (ray v w 0) * quat (ALE.orbit (ALE.angular (lift ∘ ray v w) 0) x) = _ at o
  rw [ray_zero,h.angle] at o
  rw [rotate_quat,o]
  exact (quat.hasFDerivAt.comp_hasDerivAt 0 (h.arm_line w x)).unique
    ((g.hasDerivAt.mul_const _).congr_of_eventuallyEq a)

end Band

end Ricci5.Mark
