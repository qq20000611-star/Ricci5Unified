import Ricci5.KummerMagnifyForm

/-! # Time and mixed derivatives under the parabolic rescaling -/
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

omit [FiniteDimensional ℝ X] in
theorem advect : H.advect w x = r • K.advect u (r • x) := by
  have h := (d.gen k).eq_of_nhds
  rw [orig] at h
  exact h

include n
omit [FiniteDimensional ℝ X] in
theorem slope : H.slope w x = r^2 • K.slope u (r • x) := by
  have l : DifferentiableAt ℝ (K.generator u) (r • ((0:ℝ),x)) := by
    rw [orig]
    exact (Sheet.regular_generator n).differentiableAt (by simp)
  have h := first (F:=r • K.generator u) (l.hasFDerivAt.const_smul r).differentiableAt (d.gen k)
  rw [(l.hasFDerivAt.const_smul r).fderiv,smul_smul,←sq,orig] at h
  exact h

include m
theorem dt : H.dt w x = r^2 • K.dt u (r • x) := by
  have l := rate (u:=w) ((Sheet.smooth_product m).differentiableAt (by simp))
  have h := rate (u:=u) ((Sheet.smooth_product n).differentiableAt (by simp))
  have a := h.scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_mul (r^2)) (by simp)
  rw [mul_one] at a
  refine l.unique (a.congr_of_eventuallyEq ?_)
  filter_upwards [(Mount.Fits.clock w x).eventually d.metric] with t g
  change block 1 (H.metric (w.clock t,x)) = block 1 (K.metric (u.clock (r^2*t),r • x))
  rw [g,k.clock]

omit [FiniteDimensional ℝ X] in
theorem mixed : H.mixed w x = r^2 • K.mixed u (r • x) := by
  have l := evald (rate (u:=w) (m.2.differentiableAt (by simp))) w.slope
  have h := evald (rate (u:=u) (n.2.differentiableAt (by simp))) u.slope
  have a := h.scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_mul (r^2)) (by simp)
  rw [mul_one] at a
  unfold Sheet.mixed
  rw [smul_neg]
  apply congrArg Neg.neg
  refine l.unique (a.congr_of_eventuallyEq ?_)
  filter_upwards [(Mount.Fits.clock w x).eventually d.lift] with t g
  apply smul_right_injective X d.pos.ne'
  change r • H.lift (w.clock t,x) w.slope =
    r • K.lift (u.clock (r^2*t),r • x) u.slope
  rw [g,k.clock,k.slope,map_smul]

end Matches

end Ricci5.Magnify
