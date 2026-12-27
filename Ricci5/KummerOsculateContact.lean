import Ricci5.KummerOsculateCurve

/-! # Contact of order two with the true period path -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Osculate

open Kummer.Residual (Space q Lin Jet Form Frame Pullback Change Shift)
open ALE (Spin)
open Pencil (Sheet Stroke Positive)
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : Space X} {x : X} {h : ℝ → Stroke}
    {H : Sheet X} {u : Stroke} {f : Spin × X → W}

namespace Curve
variable (d : Curve h)
include d

theorem contact : Contact (fun t => (h t).value) (h 0).curve 0 := by
  refine ⟨d.two.contDiffAt,by unfold Stroke.curve; fun_prop,(Stroke.at_zero _).symm,?_,?_⟩
  · rw [(d.value 0).hasFDerivAt.fderiv,((h 0).curve_rate 0).hasFDerivAt.fderiv,
      Stroke.slope_zero]
  let T := (ContinuousLinearMap.smulRightL ℝ ℝ Spin) (ContinuousLinearMap.id ℝ ℝ)
  have j : fderiv ℝ (fun t => (h t).value) = fun t => T (h t).slope :=
    funext fun t => (d.value t).hasFDerivAt.fderiv
  have k : fderiv ℝ (h 0).curve = fun t => T ((h 0).tangent t) :=
    funext fun t => ((h 0).curve_rate t).hasFDerivAt.fderiv
  rw [j,k]
  exact (T.hasFDerivAt.comp 0 (d.slope 0).hasFDerivAt).fderiv.trans
    (T.hasFDerivAt.comp 0 ((h 0).slope_rate 0).hasFDerivAt).fderiv.symm

theorem along {f : Spin × X → W} (g : ContDiffAt ℝ 2 f ((h 0).value,x)) :
    Contact (fun p : Space X => f ((h p.1).value,p.2)) (Pencil.along f (h 0)) (0,x) := by
  have a : Contact (fun p : Space X => (h p.1).value) (fun p => (h 0).curve p.1) (0,x) :=
    Contact.pre (h:=Prod.fst) (p:=(0,x)) d.contact contDiffAt_fst
  exact (a.pair (Contact.same contDiffAt_snd)).post g

end Curve

end Ricci5.Osculate
