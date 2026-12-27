import Ricci5.KummerMountNatural
import Ricci5.KummerPencilDilate

/-! # Dilation laws for fields, their Jacobians and Hessians at an arbitrary centre -/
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
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {e : E} {F G : E → V}

theorem first (h : DifferentiableAt ℝ F (r • e))
    (d : G =ᶠ[𝓝 e] fun p => F (r • p)) :
    fderiv ℝ G e = r • fderiv ℝ F (r • e) := by
  have k := h.hasFDerivAt.comp e ((hasFDerivAt_id e).const_smul r)
  rw [d.fderiv_eq]
  apply k.fderiv.trans
  ext y
  change fderiv ℝ F (r • e) (r • y) = _
  rw [map_smul]
  rfl

theorem second (h : ContDiffAt ℝ 2 F (r • e))
    (d : G =ᶠ[𝓝 e] fun p => F (r • p)) :
    fderiv ℝ (fderiv ℝ G) e = r^2 • fderiv ℝ (fderiv ℝ F) (r • e) := by
  have k : fderiv ℝ G =ᶠ[𝓝 e] fun p => r • fderiv ℝ F (r • p) := by
    have c : ContinuousAt (fun p : E => r • p) e := by fun_prop
    filter_upwards [d.eventuallyEq_nhds,c.eventually (h.eventually (by simp))] with p hd hp
    exact first (hp.differentiableAt (by norm_num)) hd
  have m : ContDiffAt ℝ 1 (fderiv ℝ F) (r • e) := h.fderiv_right (by norm_num)
  have a := m.differentiableAt one_ne_zero
  have b := (a.hasFDerivAt.const_smul r).differentiableAt
  rw [first (F:=r • fderiv ℝ F) b k,
    (a.hasFDerivAt.const_smul r).fderiv,smul_smul,←sq]

omit [FiniteDimensional ℝ X] in
theorem jet {A B : Space X → Form (Space X)} (m : ContDiffAt ℝ 2 A (r • p))
    (d : B =ᶠ[𝓝 p] fun z => A (r • z)) :
    spatial B p = (spatial A (r • p)).dilate r :=
  Prod.ext d.eq_of_nhds (Prod.ext (first (m.differentiableAt (by norm_num)) d) (second m d))

omit [FiniteDimensional ℝ X] in
theorem shift {A B : Space X → X} (m : ContDiffAt ℝ 2 A (r • p))
    (d : B =ᶠ[𝓝 p] fun z => A (r • z)) :
    Foliation.drift B p = (Foliation.drift A (r • p)).dilate r :=
  Prod.ext d.eq_of_nhds (Prod.ext (first (m.differentiableAt (by norm_num)) d) (second m d))

end Ricci5.Magnify
