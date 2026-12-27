import Ricci5.KummerMountSum
import Ricci5.KummerMountDrift

/-! # Pulled two-jets of the background, the frozen model and the total metric -/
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
variable (l : ContDiffAt ℝ 2 U (0,x)) (w : ContDiffAt ℝ 2 V (0,ψ x))
    (d : Pullback (map σ ψ) V U (0,x))

omit s [FiniteDimensional ℝ X] in
theorem plain (l : ContDiffAt ℝ 2 U (0,x)) (w : ContDiffAt ℝ 2 V (0,ψ x))
    (d : Pullback (map σ ψ) V U (0,x)) :
    (change (f.regular σ) J j).Pulls (spatial V (0,ψ x)) (spatial U (0,x)) := by
  have p := d.spatial (f.regular σ) (by rwa [map_zero]) l J j
  rwa [map_zero] at p

include m n
theorem fixed :
    (change (f.regular σ) J j).Pulls (K.lock u (ψ x)) (H.lock (turn σ u) x) := by
  apply f.plain j (ambient_reg (u:=(turn σ u).still) m) (ambient_reg (u:=u.still) n)
  have k := ambient (u:=u.still) f s
  rw [show turn σ u.still = (turn σ u).still by
    simp [turn,Stroke.still,Stroke.value,Stroke.bend,Stroke.slope,Stroke.speed]] at k
  exact k

theorem background :
    (change (f.regular σ) J j).Pulls (K.back u (ψ x)) (H.back (turn σ u) x) :=
  f.plain j (ambient_reg (u:=turn σ u) m) (ambient_reg n) (f.ambient s)

omit s in
theorem coated (l : ContDiffAt ℝ 2 U (0,x)) (w : ContDiffAt ℝ 2 V (0,ψ x))
    (d : Pullback (map σ ψ) (coat (K.horizontal u) V) (coat (H.horizontal (turn σ u)) U)
      (0,x)) :
    (change (f.regular σ) J j).Pulls ((K.shear u (ψ x)).coord (spatial V (0,ψ x)))
      ((H.shear (turn σ u) x).coord (spatial U (0,x))) := by
  have k := pull_coat (hor_reg (u:=turn σ u) m) l (by rw [map_zero]; exact hor_reg n)
    (by rwa [map_zero]) d (f.regular σ) J j
  rw [map_zero] at k
  exact k

theorem reference :
    (change (f.regular σ) J j).Pulls ((K.shear u (ψ x)).coord (K.back u (ψ x)))
      ((H.shear (turn σ u) x).coord (H.back (turn σ u) x)) :=
  f.coated j m n (ambient_reg (u:=turn σ u) m) (ambient_reg n) (f.bare s)

include l w d
theorem total :
    (change (f.regular σ) J j).Pulls
      ((K.shear u (ψ x)).coord (K.back u (ψ x) + spatial V (0,ψ x)))
      ((H.shear (turn σ u) x).coord (H.back (turn σ u) x + spatial U (0,x))) := by
  have k := ambient_reg (u:=turn σ u) m
  have b := ambient_reg n
  have e := f.coated (U:=H.ambient (turn σ u)+U) (V:=K.ambient u+V) j m n (k.add l) (b.add w) (f.sum s d)
  rw [spatial_add k l,spatial_add b w] at e
  exact e

end Fits

end Ricci5.Mount
