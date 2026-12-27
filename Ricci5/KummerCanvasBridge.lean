import Ricci5.KummerCanvasSlice

/-! # Comparing chart changes before and after recentering -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Canvas

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

variable {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}
variable {τ : Transition a} {σ : ℝ} {ψ : C2 → C2}

structure Bridge {a : E} (τ : Transition a) (σ : ℝ) (ψ : C2 → C2) : Prop where
  sign : σ^2 = 1
  smooth : ContDiffAt ℝ ∞ ψ (lateral a)
  map : ∀ᶠ p in 𝓝 (0,lateral a),
    τ.φ (point (height a) p) = point (height (τ.φ a)) (Mount.map σ ψ p)

def recast (L : E ≃L[ℝ] E) : Room ≃L[ℝ] Room := (placed.trans L).trans placed.symm

theorem near (a : E) : Tendsto (point (height a)) (𝓝 (0,lateral a)) (𝓝 a) := by
  simpa only [point_center] using ((point_smooth (height a)).continuous.continuousAt
    (x:=(0,lateral a))).tendsto

namespace Bridge
variable (e : Bridge τ σ ψ)
include e

theorem lateral_eq : ψ (lateral a) = lateral (τ.φ a) := by
  have h := e.map.self_of_nhds
  rw [point_center,Mount.map_zero,point_zero] at h
  simpa only [lateral,flat.symm_apply_apply] using (congrArg lateral h).symm

theorem diff : ∀ᶠ p in 𝓝 (0,lateral a), ∀ v,
    placed.symm (fderiv ℝ τ.φ (point (height a) p) (placed v)) =
      fderiv ℝ (Mount.map σ ψ) p v := by
  have d : ContDiffAt ℝ 1 (Mount.map σ ψ) (0,lateral a) :=
    (contDiffAt_const.mul contDiffAt_fst).prodMk
      ((e.smooth.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).comp ((0:ℝ),lateral a) (f:=Prod.snd) contDiffAt_snd)
  filter_upwards [e.map.eventually_nhds,(near a).eventually
    (τ.smooth.eventually (by simp)),d.eventually (by simp)] with p h f g v
  have l := (f.differentiableAt (by norm_num)).hasFDerivAt.comp p (point_deriv _ _)
  have k := (point_deriv (height (τ.φ a)) _).comp p
    (g.differentiableAt one_ne_zero).hasFDerivAt
  have r := DFunLike.congr_fun (l.unique (k.congr_of_eventuallyEq h)) v
  exact placed.symm_apply_eq.mpr r

theorem jac : (recast τ.L).toContinuousLinearMap =
    fderiv ℝ (Mount.map σ ψ) (0,lateral a) := by
  apply ContinuousLinearMap.ext
  intro v
  have h := e.diff.self_of_nhds v
  rw [point_center,←τ.jac] at h
  exact h

end Bridge

end Ricci5.Canvas
