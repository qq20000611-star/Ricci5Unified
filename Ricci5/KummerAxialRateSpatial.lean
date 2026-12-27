import Ricci5.KummerSpanGaugeUniform

/-! # Axial derivatives of scalar functions in rescaled coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialRate

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {U : J → Field} {F : Field} {x : E} {z : Y} {r s t u v h : ℝ} {i : Ix} {j : J}
  {P : Fibre →L[ℝ] ℝ} {q : C2}

def line (r : ℝ) (x y : E) := x + (r*y 0) • AxisHeat.e 0

theorem axis (x y : E) (r : ℝ) :
    HasFDerivAt (line r x)
      (((EuclideanSpace.proj (0:Ix) : E →L[ℝ] ℝ).smulRight (r • AxisHeat.e 0))) y := by
  have h := (((EuclideanSpace.proj (0:Ix) : E →L[ℝ] ℝ).hasFDerivAt (x:=y)).smul_const
    (r • AxisHeat.e 0)).const_add x
  convert h using 1
  funext u
  simp [line,smul_smul,mul_comm]

theorem spatial {g : E → ℝ} {y : E} (a : DifferentiableAt ℝ g (line r x y)) :
    dx 0 (fun u => g (line r x u)) y = r * dx 0 g (line r x y) := by
  change fderiv ℝ (g ∘ line r x) y _ = _
  rw [(a.hasFDerivAt.comp y (axis x y r)).fderiv]
  simp [dx,AxisHeat.e]

theorem second {g : E → ℝ} {y : E} (a : ContDiffAt ℝ 2 g (line r x y)) :
    dx 0 (dx 0 (fun u => g (line r x u))) y = r^2 * dx 0 (dx 0 g) (line r x y) := by
  have h : dx 0 (fun u => g (line r x u)) =ᶠ[𝓝 y] fun z => r*dx 0 g (line r x z) := by
    filter_upwards [(axis x y r).continuousAt.eventually (a.eventually (by simp))] with z l
    exact spatial (l.differentiableAt (by simp))
  have b := (dx_diff a 0).hasFDerivAt.comp y (axis x y r)
  rw [dx_congr h]
  change fderiv ℝ (r • (dx 0 g ∘ line r x)) y _ = _
  rw [(b.const_smul r).fderiv]
  simp [dx,AxisHeat.e,pow_two,mul_assoc]

end Ricci5.AxialRate
