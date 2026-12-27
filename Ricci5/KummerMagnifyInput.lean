import Ricci5.KummerMagnifyTime

/-! # Exact identity of the magnified source with the rescaled geometric source -/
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

include m n
omit [FiniteDimensional ℝ X] in
theorem twist : H.twist w x = r^2 • K.twist u (r • x) := by
  rw [Sheet.twist,Sheet.twist,d.shear k n,d.advect k,d.mixed k m n,d.slope k n]
  simp only [Shift.twist,Shift.dilate_β,Shift.dilate_d,smul_apply,
    map_smul,smul_smul,←sq,smul_sub,smul_add]

theorem input : H.input w x = (K.input u (r • x)).dilate r := by
  rw [Sheet.input,d.back k n,d.lock k n,d.shear k n,d.dt k m n,d.twist k m n,
    d.advect k,d.slope k n]
  rfl

theorem source (a : Frame (Space X) ι) (h : Jet (Space X)) :
    (H.input w x).source a (h.dilate r) = r^2 • (K.input u (r • x)).source a h := by
  rw [d.input k m n,Input.scaled]

theorem read {U V : Space X → Form (Space X)}
    (j : ContDiffAt ℝ 2 U (0,r • x)) (g : V =ᶠ[𝓝 (0,x)] fun p => U (r • p))
    (a : Frame (Space X) ι) :
    (H.input w x).source a (spatial V (0,x)) =
      r^2 • (K.input u (r • x)).source a (spatial U (0,r • x)) := by
  have q := jet (A:=U) (by rw [orig]; exact j) g
  rw [orig] at q
  rw [q,d.source k m n a]

end Matches

end Ricci5.Magnify
