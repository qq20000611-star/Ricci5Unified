import Ricci5.KummerMountClock

/-! # The differentiated motion term and its Hessian correction -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Mount

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {p : Space X} {t r : ℝ} {u : Stroke} {b : Spin} {H K : Sheet X}
    {ι : Type*} [Fintype ι] {a : Frame (Space X) ι}
    {h g : Jet (Space X)} {y z : Space X}
variable {σ : ℝ} {ψ : X → X} {U V : Space X → Form (Space X)}
namespace Fits
variable (f : Fits H K ψ u.value x) (s : σ^2 = 1)
include f s
variable {J : Space X ≃L[ℝ] Space X} (j : J.toContinuousLinearMap = fderiv ℝ (map σ ψ) (0,x))
    (m : H.Regular u.value x) (n : K.Regular u.value (ψ x))

include j
omit [FiniteDimensional ℝ X] in
theorem advect :
    J (up (H.advect (turn σ u) x)) = up (K.advect u (ψ x)) := by
  have a := (f.generator s).self_of_nhds
  rw [←j,map_zero] at a
  exact a

include m n
omit [FiniteDimensional ℝ X] in
theorem slope (y : Space X) :
    J (up (H.slope (turn σ u) x y)) +
      (change (f.regular σ) J j).K y (up (H.advect (turn σ u) x)) =
        up (K.slope u (ψ x) (J y)) := by
  have d : ContDiffAt ℝ 2 (fderiv ℝ (map σ ψ)) (0,x) :=
    (f.regular σ).fderiv_right (by norm_num)
  have k := line (d.differentiableAt (by norm_num)) y
  have h := line ((Sheet.regular_generator (u:=turn σ u) m).differentiableAt (by simp)) y
  have a : DifferentiableAt ℝ (K.generator u) (map σ ψ (0,x)) := by
    rw [map_zero]
    exact (Sheet.regular_generator n).differentiableAt (by simp)
  have b := along_comp ((f.regular σ).differentiableAt (by norm_num)) a y
  have e := (k.clm_apply (up.hasFDerivAt.comp_hasDerivAt 0 h)).unique
    ((up.hasFDerivAt.comp_hasDerivAt 0 b).congr_of_eventuallyEq
      ((ray_tendsto (0,x) y).eventually (f.generator s)))
  simp only [Function.comp_apply,ray_zero,←j,map_zero,ContinuousLinearEquiv.coe_coe] at e
  rw [add_comm]
  exact e

theorem time (l : ∀ y z, g.val y z = h.val (J y) (J z)) (y z : Space X) :
    (H.shear (turn σ u) x).rate g (H.dt (turn σ u) x) (H.mixed (turn σ u) x) y z =
    (K.shear u (ψ x)).rate h (K.dt u (ψ x)) (K.mixed u (ψ x)) (J y) (J z) := by
  have k (v : Space X) : J (shear (H.shear (turn σ u) x).β v) =
      shear (K.shear u (ψ x)).β (J v) := by
    have r := (f.commute s).self_of_nhds v
    rw [←j,map_zero] at r
    exact r
  simp only [Shift.rate_apply,l,f.dt s j m n,k,f.mixed j m n]

end Fits

end Ricci5.Mount
