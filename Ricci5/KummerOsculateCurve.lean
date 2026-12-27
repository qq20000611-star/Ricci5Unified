import Ricci5.KummerOsculatePair

/-! # Axial curves and their osculating quadratic arcs -/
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

structure Curve (h : ℝ → Stroke) : Prop where
  value : ∀ t, HasDerivAt (fun r => (h r).value) (h t).slope t
  slope : ∀ t, HasDerivAt (fun r => (h r).slope) (h t).bend t
  continuous : Continuous (fun r => (h r).bend)

def rem (h : ℝ → Stroke) (r : ℝ) := (h r).slope - (h 0).tangent r

namespace Curve
variable (d : Curve h)
include d

theorem one : ContDiff ℝ 1 (fun t => (h t).slope) := by
  apply (contDiff_succ_iff_deriv (n:=0)).mpr
  rw [show deriv (fun t => (h t).slope) = fun t => (h t).bend from
    funext fun t => (d.slope t).deriv]
  exact ⟨fun t => (d.slope t).differentiableAt,by simp,contDiff_zero.mpr d.continuous⟩

theorem two : ContDiff ℝ 2 (fun t => (h t).value) := by
  apply (contDiff_succ_iff_deriv (n:=1)).mpr
  rw [show deriv (fun t => (h t).value) = fun t => (h t).slope from
    funext fun t => (d.value t).deriv]
  exact ⟨fun t => (d.value t).differentiableAt,by simp,d.one⟩

theorem correction {A : Space X → Lin Spin X} (k : ContDiffAt ℝ 2 A (0,x)) :
    Coframe.Correction A (rem h) (0,x) := by
  refine ⟨k,d.one.contDiffAt.sub (by unfold Stroke.tangent; fun_prop),?_,?_⟩
  · simp [rem,q]
  have t := ((d.slope 0).sub ((h 0).slope_rate 0)).hasFDerivAt
  rw [sub_self] at t
  exact t.fderiv.trans (by ext; simp)

end Curve

end Ricci5.Osculate
