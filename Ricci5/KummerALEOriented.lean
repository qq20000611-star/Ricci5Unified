import Ricci5.KummerALERotation

/-! # Exact equivariance of period velocities and accelerations -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer.PeriodFrame
open scoped Quaternion
variable {q p : ℍ} {Q : ℝ → ℍ} {A : ℝ → Spin} {U : ℝ → Spin} {B f : ℝ → ℝ}

def axis (b : ℝ) : Spin := ![0,0,b]

theorem axis_rate (k : HasDerivAt B d t) : HasDerivAt (fun s => axis (B s)) (axis d) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [axis] <;> first | exact k | exact hasDerivAt_const _ _

theorem velocity_eq (b d : ℝ) (u : Spin) :
    axis d - crossProduct3 u (axis b) = velocity b d u := by
  funext i
  fin_cases i <;> simp [axis,velocity,crossProduct3,mul_comm]

theorem world_sub (q : ℍ) (u v : Spin) : world q (u-v) = world q u - world q v := by
  simp [world,mul_sub,sub_mul]
theorem world_mul (q : ℍ) (b : ℝ) (v : Spin) : world q (b • v) = b • world q v := by
  simp [world,Algebra.smul_mul_assoc]

def curve (B : ℝ → ℝ) (Q : ℝ → ℍ) (t : ℝ) := world (Q t) (axis (B t))

theorem curve_first (k : HasDerivAt B d t) (h : DifferentiableAt ℝ Q t)
    (g : ∀ᶠ s in 𝓝 t, Quaternion.normSq (Q s) = 1) :
    HasDerivAt (curve B Q) (world (Q t) (velocity (B t) d (angular Q t))) t := by
  rw [←velocity_eq]
  exact world_deriv h g (axis_rate k)

theorem curve_second (k : ∀ᶠ s in 𝓝 t, HasDerivAt B (f s) s)
    (h : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ Q s)
    (g : ∀ᶠ s in 𝓝 t, Quaternion.normSq (Q s) = 1)
    (l : SpinRate (direction B f (angular Q)) v t) :
    HasDerivAt (deriv (curve B Q))
      (world (Q t) (v-crossProduct3 (angular Q t) (direction B f (angular Q) t))) t := by
  apply (world_deriv h.self_of_nhds g (hasDerivAt_pi.mpr l)).congr_of_eventuallyEq
  filter_upwards [k,h,eventually_eventually_nhds.mpr g] with s b y n
  exact (curve_first b y n).deriv

theorem oriented (h : 0 < Kummer.PeriodFrame.horizontal v) :
    world (lift v) (axis (magnitude v)) = v := by
  have e : 0 < magnitude v :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg _))
  have a : body (axis (magnitude v)) = magnitude v • imaginary 1 0 0 := by
    ext <;> simp [body_eq,axis,imaginary]
  rw [world,a,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,lift_carries h,map_smul,flat_eq]
  funext i
  fin_cases i <;> simp [imaginary,mul_div_cancel₀ _ e.ne']

end Ricci5.ALE
