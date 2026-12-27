import Ricci5.KummerMountStatic

/-! # Naturality of the unshifted fields, the spatial shift and the temporal generator -/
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
include f

omit [FiniteDimensional ℝ X] in
theorem regular (σ : ℝ) : ContDiffAt ℝ 3 (map σ ψ) (0,x) := by
  exact (contDiffAt_const.mul contDiffAt_fst).prodMk
    ((f.smooth.of_le (by simp)).comp _ contDiffAt_snd)

omit [FiniteDimensional ℝ X] in
theorem nearby : ∀ᶠ p : Space X in 𝓝 (0,x), DifferentiableAt ℝ ψ p.2 :=
  (continuousAt_snd.tendsto (x:=(0,x))).eventually
    (show ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ y from
      ((f.smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
        fun _ h => h.differentiableAt one_ne_zero)

include s
theorem ambient : Pullback (map σ ψ) (K.ambient u) (H.ambient (turn σ u)) (0,x) := by
  filter_upwards [(approach (turn σ u) x).eventually f.metric, f.nearby] with p h d y z
  rw [map_diff d,map_diff d]
  change block 1 (H.metric ((turn σ u).curve p.1,p.2)) y z =
    block 1 (K.metric (u.curve (σ*p.1),ψ p.2)) _ _
  rw [block_apply,block_apply,h]
  simp only [curve s]
  apply congrArg (· + K.metric (u.curve (σ*p.1),ψ p.2) (fderiv ℝ ψ p.2 y.2) (fderiv ℝ ψ p.2 z.2))
  change 1*y.1*z.1 = 1*(σ*y.1)*(σ*z.1)
  linear_combination - y.1*z.1*s

omit [FiniteDimensional ℝ X] in
theorem horizontal : ∀ᶠ p in 𝓝 (0,x),
    fderiv ℝ ψ p.2 (H.horizontal (turn σ u) p) = σ • K.horizontal u (map σ ψ p) := by
  filter_upwards [(approach (turn σ u) x).eventually f.lift] with p h
  change fderiv ℝ ψ p.2 (-H.lift ((turn σ u).curve p.1,p.2) ((turn σ u).tangent p.1)) =
    σ • (-K.lift (u.curve (σ*p.1),ψ p.2) (u.tangent (σ*p.1)))
  rw [map_neg,h,tangent s,curve s,map_smul,smul_neg]

omit [FiniteDimensional ℝ X] in
theorem generator : ∀ᶠ p in 𝓝 (0,x),
    fderiv ℝ (map σ ψ) p (up (H.generator (turn σ u) p)) =
      up (K.generator u (map σ ψ p)) := by
  filter_upwards [(approach (turn σ u) x).eventually f.lift,f.nearby] with p h d
  rw [map_diff d]
  change (σ*0,fderiv ℝ ψ p.2 (-H.lift ((turn σ u).curve p.1,p.2) u.speed)) =
    ((0:ℝ),-K.lift (u.curve (σ*p.1),ψ p.2) u.speed)
  rw [mul_zero,map_neg,h,curve s]

end Fits

end Ricci5.Mount
