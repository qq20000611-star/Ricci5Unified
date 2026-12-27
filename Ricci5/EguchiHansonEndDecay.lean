import Ricci5.EguchiHansonExteriorMaximum
import Ricci5.EguchiHansonDipole

/-! Sharp estimates on the four-dimensional end. The first barrier
controls a component by r⁻². The second controls an odd difference by
the height above its plane times r⁻⁴. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf

def SmallAtInfinity (f : Source → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ R : ℝ, ∀ x, R≤mass x → |f x|≤ε

private theorem barrier {l f : Source → ℝ} {p q k C : ℝ}
    (hl : Continuous l) (hk : 1<k) (hq : q≤p) (hc : 0<C)
    (sf : ∀ x, 1≤mass x → ContDiffAt ℝ 2 f x) (dec : SmallAtInfinity f)
    (sp : ∀ x, x≠0 → ContDiffAt ℝ 2 (fun y => l y*mass y^p) x)
    (sq : ∀ x, x≠0 → ContDiffAt ℝ 2 (fun y => l y*mass y^q) x)
    (harm : ∀ x, x≠0 → lap (fun y => l y*mass y^p) x=0)
    (other : ∀ x, x≠0 → lap (fun y => l y*mass y^q) x=k*l x*mass x^(q-1))
    (sphere : ∀ x, mass x=1 → 0≤l x → |f x|≤C*l x)
    (face : ∀ x, 1≤mass x → l x=0 → f x=0)
    (residual : ∀ x, 1<mass x → 0<l x → |lap f x|≤C*l x*mass x^(q-1))
    (x : Source) (hx : 1≤mass x) (lx : 0≤l x) :
    |f x|≤2*C*(l x*mass x^p) := by
  let w := fun y => (2*C)*(l y*mass y^p)+(-C)*(l y*mass y^q)
  have nz (y) (hy : 1≤mass y) : y≠0 := by
    intro e
    have h := (mass_eq_zero_iff y).mpr e
    linarith
  have sw (y) (hy : 1≤mass y) : ContDiffAt ℝ 2 w y :=
    (contDiffAt_const.mul (sp y (nz _ hy))).add (contDiffAt_const.mul (sq y (nz _ hy)))
  have positive (y) (hy : 1≤mass y) (ly : 0≤l y) : 0≤w y := by
    have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy hq) (mul_nonneg hc.le ly)
    have hm := mass_pos (nz y hy)
    unfold w
    linarith [show 0≤C*l y*mass y^p by positivity]
  have sigma (r : ℝ) (hr : |r|=1) : r*f x≤w x := by
    apply comparison (f:=fun y => r*f y) hl (fun y hy => contDiffAt_const.mul (sf _ hy)) sw _ positive _ _ _ x hx lx
    · intro ε he
      obtain ⟨R,hR⟩ := dec ε he
      exact ⟨R,fun y hy => (le_abs_self _).trans (by rw [abs_mul,hr,one_mul]; exact hR _ hy)⟩
    · intro y hy ly
      apply (le_abs_self _).trans
      simp only [abs_mul,hr,one_mul,w,hy,Real.one_rpow,mul_one]
      linarith [sphere _ hy ly]
    · intro y hy ly
      change r*f y≤w y
      rw [face y hy ly,mul_zero]
      exact positive _ hy ly.ge
    · intro y hy ly
      have hn := nz y hy.le
      have mp := mass_pos hn
      have b : -(C*l y*mass y^(q-1))≤r*lap f y := by
        apply (abs_le.mp ?_).1
        rw [abs_mul,hr,one_mul]
        exact residual _ hy ly
      unfold w
      rw [lap_add (contDiffAt_const.mul (sp y hn)) (contDiffAt_const.mul (sq y hn)),
        lap_scale,lap_scale,lap_scale,harm y hn,other y hn]
      have kpos := mul_lt_mul_of_pos_right hk (show 0<C*l y*mass y^(q-1) by positivity)
      linarith
  have upper : w x≤2*C*(l x*mass x^p) := by
    have mp := mass_pos (nz _ hx)
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have h₁ := sigma 1 (by norm_num)
  have h₂ := sigma (-1) (by norm_num)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem inverse_square {f : Source → ℝ} {C : ℝ} (hc : 0<C)
    (sf : ∀ x, 1≤mass x → ContDiffAt ℝ 2 f x) (dec : SmallAtInfinity f)
    (sphere : ∀ x, mass x=1 → |f x|≤C)
    (res : ∀ x, 1<mass x → |lap f x|≤C*mass x^(-3:ℝ))
    (x : Source) (hx : 1≤mass x) : |f x|≤2*C*mass x^(-1:ℝ) := by
  have b := barrier (l:=fun _ => 1) (p:= -1) (q:= -2) (k:=8) continuous_const
    (by norm_num) (by norm_num) hc sf dec
    (fun y hy => by simpa only [one_mul] using radial_smooth (-1) hy)
    (fun y hy => by simpa only [one_mul] using radial_smooth (-2) hy)
    (fun y hy => by simp only [one_mul,lap_radial (-1) hy]; ring)
    (fun y hy => by simp only [one_mul,lap_radial (-2) hy]; ring)
    (fun y hy _ => by simpa using sphere y hy) (by intros; norm_num at *)
    (fun y hy _ => by simpa only [mul_one,show (-2:ℝ)-1= -3 by norm_num] using res y hy)
    x hx zero_le_one
  simpa only [one_mul] using b

theorem odd_decay (l : Source →L[ℝ] ℝ) {f : Source → ℝ} {C : ℝ} (hc : 0<C)
    (sf : ∀ x, 1≤mass x → ContDiffAt ℝ 2 f x) (dec : SmallAtInfinity f)
    (sphere : ∀ x, mass x=1 → 0≤l x → |f x|≤C*l x)
    (face : ∀ x, 1≤mass x → l x=0 → f x=0)
    (res : ∀ x, 1<mass x → 0<l x → |lap f x|≤C*l x*mass x^((-5/2:ℝ)-1))
    (x : Source) (hx : 1≤mass x) (lx : 0≤l x) : |f x|≤2*C*(l x*mass x^(-2:ℝ)) := by
  apply barrier (p:= -2) (q:= -5/2) (k:=5) l.continuous (by norm_num) (by norm_num)
    hc sf dec (fun y hy => dipole_smooth _ _ hy) (fun y hy => dipole_smooth _ _ hy) _ _ sphere face res x hx lx
  · intro y hy
    change lap (dipole l (-2)) y=0
    rw [dipole_lap _ _ hy]
    ring
  · intro y hy
    change lap (dipole l (-5/2)) y=_
    rw [dipole_lap _ _ hy]
    ring

end Ricci5.Kummer.FlatCone.Exterior
