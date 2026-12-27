import Ricci5.KummerMarkDerivative
import Ricci5.KummerB4Derivatives

/-! # Differentiating the period marking in an arbitrary tangent direction -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Kummer.Residual (ray line ray_zero)

def spin (v w : Spin) := (2:ℝ) • ALE.axes (star (lift v) * fderiv ℝ lift v w)
def arm (v w : Spin) (x : C2) := fderiv ℝ (fun p => go p x) v w

theorem spin_scale (v w : Spin) (k : 0 < r) :
    spin (r • v) (r • w) = spin v w := by
  have c := lift_derivative_scale 1 v k
  rw [pow_one] at c
  have e := congrArg (fun f => f (fun _ => w)) c
  have g : fderiv ℝ lift v w = r • fderiv ℝ lift (r • v) w := by
    simpa only [smul_apply,iteratedFDeriv_one_apply] using! e
  rw [spin,spin,lift_scale _ k,map_smul,g]

theorem spin_add (v u w : Spin) : spin v (u+w) = spin v u + spin v w := by
  simp only [spin,map_add,mul_add,smul_add]

theorem spin_smul (v w : Spin) (r : ℝ) : spin v (r • w) = r • spin v w := by
  simp only [spin,map_smul,Algebra.mul_smul_comm]
  rw [smul_comm]

namespace Band
variable (h : Band v)
include h
theorem angle (w : Spin) :
    ALE.angular (lift ∘ ray v w) 0 = spin v w := by
  rw [ALE.angular,Function.comp_apply,ray_zero]
  have e := line ((lift_smoothAt h.1).differentiableAt (by simp)) w
  rw [show deriv (lift ∘ ray v w) 0 = fderiv ℝ lift v w from e.deriv]
  rfl

theorem arm_line (w : Spin) (x : C2) :
    HasDerivAt (fun t => go (ray v w t) x) (arm v w x) 0 :=
  line ((h.phase x).differentiableAt (by simp)) w

end Band

end Ricci5.Mark
