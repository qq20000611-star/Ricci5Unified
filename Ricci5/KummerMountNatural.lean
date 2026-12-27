import Ricci5.KummerMountClassical

/-! # Tensoriality of the full nonlinear elliptic part with drift and frozen subtraction -/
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
variable (e : (H.input (turn σ u) x).Valid (spatial U (0,x)))
    (c : (K.input u (ψ x)).Valid (spatial V (0,ψ x)))
include l w d e c m n

theorem flow (a : Frame (Space X) ι) (y z : Space X) :
    (H.input (turn σ u) x).flow a (spatial U (0,x)) y z =
      (K.input u (ψ x)).flow a (spatial V (0,ψ x)) (J y) (J z) := by
  have T := f.total s j m n l w d
  have A := f.reference s j m n
  have W := f.plain j l w d
  have P := f.background s j m n
  have k (y z : Space X) :
      (H.back (turn σ u) x + spatial U (0,x)).val y z =
        (K.back u (ψ x) + spatial V (0,ψ x)).val (J y) (J z) := by
    simp only [Jet.add_val,add_apply,P.base,W.base]
    rfl
  have L := T.lie (du:=⇑(up.comp (H.slope (turn σ u) x)))
    (dw:=⇑(up.comp (K.slope u (ψ x)))) (f.advect s j) (f.slope s j m n)
  have R := T.natural ((K.shear u (ψ x)).coord_metric c.shear c.total)
    ((H.shear (turn σ u) x).coord_metric e.shear e.total) A
    ((K.shear u (ψ x)).coord_metric c.shear c.metric)
    ((H.shear (turn σ u) x).coord_metric e.shear e.metric) a
  rw [equation e,equation c,f.time s j m n k,L,R]
  simp only [change,f.inverse s j]

theorem source (a : Frame (Space X) ι) (y z : Space X) :
    (H.input (turn σ u) x).source a (spatial U (0,x)) y z =
      (K.input u (ψ x)).source a (spatial V (0,ψ x)) (J y) (J z) := by
  rw [Input.source_eq,Input.source_eq,f.flow s j m n l w d e c]
  have k := Spatial.pull_lich (f.fixed s j m n) c.frozen e.frozen (f.plain j l w d) a y z
  exact congrArg (fun v => -(v + (K.input u (ψ x)).flow a (spatial V (0,ψ x)) (J y) (J z))) k

end Fits

end Ricci5.Mount
