import Ricci5.KummerMountAlong

/-! # Commutation with shear, its inverse and the pullback of coordinate tensors -/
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

omit [FiniteDimensional ℝ X] in
theorem commute : ∀ᶠ p : Space X in 𝓝 (0,x), ∀ y,
    fderiv ℝ (map σ ψ) p (shear (H.horizontal (turn σ u) p) y) =
      shear (K.horizontal u (map σ ψ p)) (fderiv ℝ (map σ ψ) p y) := by
  filter_upwards [f.horizontal s,f.nearby] with p h d y
  rw [map_diff d,map_diff d,shear_apply,shear_apply]
  apply Prod.ext
  · change σ*(y.1+y.1*0) = σ*y.1+σ*y.1*0
    ring
  change fderiv ℝ ψ p.2 (y.2+y.1 • H.horizontal (turn σ u) p) =
    fderiv ℝ ψ p.2 y.2 + (σ*y.1) • K.horizontal u (map σ ψ p)
  rw [map_add,map_smul,h,smul_smul,mul_comm y.1]

omit [FiniteDimensional ℝ X] in
theorem inverse {J : Space X ≃L[ℝ] Space X}
    (j : J.toContinuousLinearMap = fderiv ℝ (map σ ψ) (0,x)) (y : Space X) :
    J ((H.shear (turn σ u) x).J y) = (K.shear u (ψ x)).J (J y) := by
  have k := (f.commute s).self_of_nhds ((H.shear (turn σ u) x).J y)
  rw [←j,map_zero] at k
  change J (shear (H.shear (turn σ u) x).β ((H.shear (turn σ u) x).J y)) =
    shear (K.shear u (ψ x)).β (J ((H.shear (turn σ u) x).J y)) at k
  rw [Shift.shear_J] at k
  rw [k]
  exact ((K.shear u (ψ x)).J.apply_symm_apply _).symm

theorem raw (h : Pullback (map σ ψ) V U (0,x)) :
    Pullback (map σ ψ) (coat (K.horizontal u) V) (coat (H.horizontal (turn σ u)) U) (0,x) := by
  filter_upwards [f.commute s,h] with p k h y z
  rw [coat_apply,coat_apply,h,k,k]

theorem bare : Pullback (map σ ψ) (coat (K.horizontal u) (K.ambient u))
    (coat (H.horizontal (turn σ u)) (H.ambient (turn σ u))) (0,x) :=
  f.raw s (f.ambient s)

theorem sum (h : Pullback (map σ ψ) V U (0,x)) :
    Pullback (map σ ψ) (coat (K.horizontal u) (K.ambient u+V))
      (coat (H.horizontal (turn σ u)) (H.ambient (turn σ u)+U)) (0,x) := by
  apply f.raw s
  filter_upwards [f.ambient s,h] with p k h y z
  simp only [Pi.add_apply,add_apply,k,h]

end Fits

end Ricci5.Mount
