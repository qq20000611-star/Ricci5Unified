import Ricci5.KummerBaseMetricPositive

/-! # Decomposition of the real derivative into transverse and axial blocks -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BaseMetric

open ProductAtlas Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open Kummer.Residual (Form Space)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
variable {M : Mark.Tensor} {v w : Spin} {x y : E} 
  {S T α t : ℝ} {z : Y}

variable [FlatShape] {p q : FiveManifold} {a b : Site}

omit [FlatShape] in
theorem derivative {φ : C2 → C2} (j : ContDiffAt ℂ ⊤ φ (lateral x)) (t : ℝ) (y : E) :
    fderiv ℝ (fun u => flat (φ (lateral u),height u + t)) x y =
      flat (fderiv ℂ φ (lateral x) (lateral y),height y) := by
  have g := (hasFDerivAt_fst (𝕜:=ℝ) (p:=flat.symm x)).comp x flat.symm.hasFDerivAt
  have h := (hasFDerivAt_snd (𝕜:=ℝ) (p:=flat.symm x)).comp x flat.symm.hasFDerivAt
  have l := j.differentiableAt (by simp)
  have k := flat.hasFDerivAt.comp x ((((l.hasFDerivAt.restrictScalars ℝ).comp x g)).prodMk
    (h.add_const t))
  exact DFunLike.congr_fun k.fderiv y

theorem lateral_at (a : Site) (p : FiveManifold) : lateral (a.chart p) = a.plane p.1 := by
  rw [lateral,a.eval,flat.symm_apply_apply]

theorem split_jac (m : p ∈ a.chart.source) (n : p ∈ b.chart.source) (x : E) :
    a.jac b p x = flat (fderiv ℂ (a.change b) (a.plane p.1) (lateral x),height x) := by
  obtain ⟨r,h⟩ := Site.factored (a.chart.map_source m) (show a.chart.symm (a.chart p) ∈ b.chart.source
    by rwa [a.chart.left_inv m])
  have k : ContDiffAt ℂ ⊤ (a.change b) (lateral (a.chart p)) := by
    rw [lateral_at]
    apply atlas_change_analytic a.member b.member
    · exact a.plane.map_source ((a.source p).mp m).1
    · rw [a.plane.left_inv ((a.source p).mp m).1]
      exact ((b.source p).mp n).1
  rw [Site.jac,h.fderiv_eq,←lateral_at a p]
  exact derivative k _ _

end Ricci5.BaseMetric
