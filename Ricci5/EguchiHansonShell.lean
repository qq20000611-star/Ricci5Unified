import Ricci5.EguchiHansonAngular

/-! Derive sphere estimates from ordinary pointwise first derivative
bounds. The mean value segment stays on the end for nearby points. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf

theorem mass_le_norm (x : Source) : mass x≤4*‖x‖^2 := by
  have e (i : Fin 4) : x i^2≤‖x‖^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i) _
  unfold mass
  linarith only [e 0,e 1,e 2,e 3]

theorem mass_lower {r : ℝ} (hr : 0<r) {x : Source} (hx : mass x=r^2)
    {z : Source} (hz : z∈closedBall x (r/4)) : (r/2)^2≤mass z := by
  have dist : ‖z-x‖≤r/4 := by rwa [mem_closedBall,dist_eq_norm] at hz
  have hd := (mass_le_norm (z-x)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) dist 2) (by norm_num))
  have par : mass x+mass ((2:ℝ) • z-x)=2*mass z+2*mass (z-x) := by
    simp only [mass,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  linarith only [hx,hd,par,mass_nonneg ((2:ℝ) • z-x)]

theorem sphere_lipschitz {r A : ℝ} (hr : 0<r) (ha : 0≤A) {g : Source → ℝ}
    (bound : ∀ z, mass z=r^2 → |g z|≤A*r)
    (deriv : ∀ z, (r/2)^2≤mass z → DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z‖≤A)
    {x y : Source} (hx : mass x=r^2) (hy : mass y=r^2) :
    |g x-g y|≤8*A*‖x-y‖ := by
  by_cases d : ‖x-y‖≤r/4
  · have mem : y∈closedBall x (r/4) := by rwa [mem_closedBall,dist_comm,dist_eq_norm]
    have h := (convex_closedBall x (r/4)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (deriv z (mass_lower hr hx hz)).1)
      (fun z hz => (deriv z (mass_lower hr hx hz)).2) mem (mem_closedBall_self (by positivity))
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith : A≤8*A) (norm_nonneg _))
  · apply (abs_sub _ _).trans
    linarith [bound x hx,bound y hy,mul_le_mul_of_nonneg_left (le_of_not_ge d) ha]

end Ricci5.Kummer.FlatCone.Exterior
