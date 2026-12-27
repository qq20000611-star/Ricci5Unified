import Ricci5.KummerMagnifyScale

/-! # Pulling the metric, spatial shear and drift along a magnified chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Magnify

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {p : Space X} {t r : ℝ} {u : Stroke} {b : Spin} {H K : Sheet X}
    {ι : Type*} [Fintype ι] {a : Frame (Space X) ι}
    {h g : Jet (Space X)} {y z : Space X}
variable {s : ℝ} {w : Stroke}
namespace Matches
variable (d : Matches r s H K w.value x) (k : Related r s u w)
    (m : H.Regular w.value x) (n : K.Regular u.value (r • x))
include d k

omit d k [FiniteDimensional ℝ X] in
theorem orig (r : ℝ) (x : X) : r • ((0:ℝ),x) = (0,r • x) := Prod.ext (smul_zero _) rfl

theorem ambient :
    H.ambient w =ᶠ[𝓝 (0,x)] fun p => K.ambient u (r • p) := by
  filter_upwards [(Mount.approach w x).eventually d.metric] with p h
  change block 1 (H.metric (w.curve p.1,p.2)) =
    block 1 (K.metric (u.curve (r*p.1),r • p.2))
  rw [h,k.path]

omit [FiniteDimensional ℝ X] in
theorem hor : H.horizontal w =ᶠ[𝓝 (0,x)] fun p => K.horizontal u (r • p) := by
  filter_upwards [(Mount.approach w x).eventually d.lift] with p h
  apply smul_right_injective X d.pos.ne'
  change r • (-H.lift (w.curve p.1,p.2) (w.tangent p.1)) =
    r • (-K.lift (u.curve (r*p.1),r • p.2) (u.tangent (r*p.1)))
  rw [smul_neg,h,k.path,k.tangent,map_smul,smul_neg]

omit [FiniteDimensional ℝ X] in
theorem gen : H.generator w =ᶠ[𝓝 (0,x)] fun p => r • K.generator u (r • p) := by
  filter_upwards [(Mount.approach w x).eventually d.lift] with p h
  apply smul_right_injective X d.pos.ne'
  change r • (-H.lift (w.curve p.1,p.2) w.speed) =
    r • r • (-K.lift (u.curve (r*p.1),r • p.2) u.speed)
  rw [smul_neg,h,k.path,k.speed,map_smul,smul_smul,←sq,smul_neg]

include n
theorem back : H.back w x = (K.back u (r • x)).dilate r := by
  have h := jet (by rw [orig]; exact Mount.ambient_reg n) (d.ambient k)
  rw [orig] at h
  exact h

theorem lock : H.lock w x = (K.lock u (r • x)).dilate r :=
  back d k.still n

omit [FiniteDimensional ℝ X] in
theorem shear : H.shear w x = (K.shear u (r • x)).dilate r := by
  have h := shift (by rw [orig]; exact Mount.hor_reg n) (d.hor k)
  rw [orig] at h
  exact h

end Matches

end Ricci5.Magnify
