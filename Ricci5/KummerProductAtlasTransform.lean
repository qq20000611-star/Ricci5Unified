import Ricci5.KummerProductAtlasOutput

/-! # Spatial changes conjugated into the real coordinate model -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

open AtlasHeat Parametrix
variable {g l : Jet Space5} {b : Sharp Space5} {x y : Space5}
  {U W : J → Field} {T α t : ℝ} {z : Y} {i j k : Ix} {c d : J}

def conj (φ : E → E) : Space5 → Space5 := eu.symm ∘ φ ∘ eu

theorem conjugate {φ : E → E} (d : DifferentiableAt ℝ φ (eu x)) (v : Space5) :
    fderiv ℝ (conj φ) x v = eu.symm (fderiv ℝ φ (eu x) (eu v)) := by
  unfold conj
  rw [(eu.symm.hasFDerivAt.comp x (d.hasFDerivAt.comp x eu.hasFDerivAt)).fderiv]
  rfl

structure Transition (u : E) where
  φ : E → E
  smooth : ContDiffAt ℝ 3 φ u
  L : E ≃L[ℝ] E
  jac : L.toContinuousLinearMap = fderiv ℝ φ u

namespace Transition
variable {u : E} (r : Transition u)
def real := (eu.trans r.L).trans eu.symm
def map (t : ℝ) : Y := (t,r.φ u)
def act := assign r.L.toContinuousLinearMap

theorem base : conj r.φ (eu.symm u) = eu.symm (r.φ u) := by
  simp [conj]

theorem regular : ContDiffAt ℝ 3 (conj r.φ) (eu.symm u) :=
  eu.symm.contDiff.contDiffAt.comp _ ((show ContDiffAt ℝ 3 r.φ (eu (eu.symm u)) by
    rw [eu.apply_symm_apply]; exact r.smooth).comp _ eu.contDiff.contDiffAt)

theorem derivative : r.real.toContinuousLinearMap = fderiv ℝ (conj r.φ) (eu.symm u) := by
  have h : DifferentiableAt ℝ r.φ (eu (eu.symm u)) := by
    rw [eu.apply_symm_apply]; exact r.smooth.differentiableAt (by norm_num)
  apply ContinuousLinearMap.ext
  intro x
  rw [conjugate h,eu.apply_symm_apply,←r.jac]
  rfl

def change := Kummer.Residual.change r.regular r.real r.derivative

def Transports (U W : J → Field) :=
  ∀ᶠ y in 𝓝 u, ∀ t, live U (t,y) = assign (fderiv ℝ r.φ y) (live W (t,r.φ y))

end Transition

end Ricci5.ProductAtlas
