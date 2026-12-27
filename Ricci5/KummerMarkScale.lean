import Ricci5.KummerMarkBody

/-! # Derivatives of the moving marking obey the collar dilation law -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Kummer.Residual (ray line ray_zero ray_tendsto)

theorem scaled_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (p x : E) (t : ℝ) : ray (c • p) (c • x) t = c • ray p x t := by
  rw [ray,ray,smul_add,smul_comm c t]

theorem scaled_derivative {f g : C2 → C2} (d : DifferentiableAt ℝ f x)
    (e : DifferentiableAt ℝ g (r • x)) (k : 0 < r)
    (h : ∀ y, g (r • y) = r • f y) (j : C2) :
    fderiv ℝ g (r • x) j = fderiv ℝ f x j := by
  have t := line e (r • j)
  simp only [scaled_ray,h,map_smul] at t
  exact (smul_right_injective _ k.ne') (t.unique ((line d j).const_smul r))

namespace Band
variable (h : Band v)
include h

theorem arm_scaled (k : 0 < r) (w : Spin) (x : C2) :
    arm (r^2 • v) (r^2 • w) (r • x) = r • arm v w x := by
  have b := (h.rescale (sq_pos_of_pos k)).arm_line (r^2 • w) (r • x)
  simp only [scaled_ray,go_scale _ k] at b
  exact b.unique ((h.arm_line w x).const_smul r)

theorem forward_scaled (k : 0 < r) (x j : C2) :
    fderiv ℝ (go (r^2 • v)) (r • x) j = fderiv ℝ (go v) x j :=
  scaled_derivative (h.go_deriv x).differentiableAt
    ((h.rescale (sq_pos_of_pos k)).go_deriv _).differentiableAt k (go_scale v k) j

theorem back_scaled (k : 0 < r) (x j : C2) :
    fderiv ℝ (back (r^2 • v)) (r • x) j = fderiv ℝ (back v) x j :=
  scaled_derivative (h.back_deriv x).differentiableAt
    ((h.rescale (sq_pos_of_pos k)).back_deriv _).differentiableAt k (back_scale v k) j

end Band

end Ricci5.Mark
