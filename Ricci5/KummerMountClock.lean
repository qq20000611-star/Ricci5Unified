import Ricci5.KummerMountCommute

/-! # Naturality of instantaneous rates with the mixed phase derivative held zero -/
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

omit f s [FiniteDimensional ℝ X] [NormedSpace ℝ X] in
theorem clock (u : Stroke) (x : X) :
    Tendsto (fun t => (u.clock t,x)) (𝓝 0) (𝓝 (u.value,x)) := by
  simpa using ((u.time_rate 0).continuousAt.tendsto.prodMk_nhds (tendsto_const_nhds (x:=x)))

include j
omit [FiniteDimensional ℝ X] s in
theorem derivative (y : Space X) :
    J y = (σ*y.1,fderiv ℝ ψ x y.2) := by
  rw [←ContinuousLinearEquiv.coe_coe, j]
  exact map_diff f.nearby.self_of_nhds σ y

include m n
theorem dt (y z : Space X) :
    H.dt (turn σ u) x y z = K.dt u (ψ x) (J y) (J z) := by
  have l := rate (u:=u) ((Sheet.smooth_product m).differentiableAt (by simp))
  have r := rate (u:=u) ((Sheet.smooth_product n).differentiableAt (by simp))
  refine (evald (evald l y) z).unique ((evald (evald r (J y)) (J z)).congr_of_eventuallyEq ?_)
  filter_upwards [(clock u x).eventually f.metric] with t ht
  simp only [Sheet.product,block_apply,f.derivative j,ht]
  apply congrArg (· + K.metric (u.clock t,ψ x) (fderiv ℝ ψ x y.2) (fderiv ℝ ψ x z.2))
  change 1*y.1*z.1 = 1*(σ*y.1)*(σ*z.1)
  linear_combination -y.1*z.1*s

omit [FiniteDimensional ℝ X] s in
theorem mixed (y : Space X) :
    J (q y • up (H.mixed (turn σ u) x)) = q (J y) • up (K.mixed u (ψ x)) := by
  have l := rate (u:=u) (m.2.differentiableAt (by simp))
  have r := rate (u:=u) (n.2.differentiableAt (by simp))
  have w : fderiv ℝ ψ x (ticks H.lift u x u.slope) = ticks K.lift u (ψ x) u.slope := by
    refine ((fderiv ℝ ψ x).hasFDerivAt.comp_hasDerivAt 0 (evald l u.slope)).unique
      ((evald r u.slope).congr_of_eventuallyEq ?_)
    filter_upwards [(clock u x).eventually f.lift] with t ht
    exact ht _
  rw [f.derivative j,f.derivative j]
  apply Prod.ext
  · change σ*(y.1*0) = σ*y.1*0; ring
  change fderiv ℝ ψ x (y.1 • (-ticks H.lift u x (σ • u.slope))) =
    (σ*y.1) • (-ticks K.lift u (ψ x) u.slope)
  rw [map_smul,map_neg,map_smul,map_smul,w,←smul_neg,smul_smul,mul_comm y.1]

end Fits

end Ricci5.Mount
