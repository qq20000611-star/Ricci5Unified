import Ricci5.KummerLocalGaugeJet
import Ricci5.KummerForwardLocal
import Ricci5.MetricScaling

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! First spatial derivatives of the normalized one-form are bounded
linear readings on the fixed weighted solution space. The chart weight
is constant in the spatial variables and can be applied after evaluation. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric (partialDeriv partial_scale)
open ChartCompactness (linear_partial)

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ : ℝ}

def chartGaugePartialCLM (P : BackgroundScale) {p : Resolved → SchauderPatch}
    {δ : ℝ} (ν α : ℝ) (y : Resolved) {x : E} (hx : x ∈ ball (p y).center δ)
    (i j : Fin 4) : WeightedC2 P p ν α δ →L[ℝ] ℝ :=
  let L : WeightedC2 P p ν α δ →ₗ[ℝ] (E → E) :=
    (patchReadLinear P (p y) ν).comp WeightedC2.toForm
  have diff (w : WeightedC2 P p ν α δ) : DifferentiableAt ℝ (L w) x :=
    (w.patch_regular y hx).differentiableAt (by norm_num)
  let D : WeightedC2 P p ν α δ →ₗ[ℝ] ℝ := {
    toFun w := fderiv ℝ (L w) x (Pi.single i 1) j
    map_add' v w := by
      rw [map_add L, fderiv_add (diff v) (diff w)]
      rfl
    map_smul' a w := by
      rw [map_smul L, fderiv_const_smul_field]
      rfl }
  ((p y).scale P ^ (ν+1))⁻¹ • D.mkContinuous 1 (fun w => by
    rw [one_mul]
    have axis : ‖fderiv ℝ (L w) x (Pi.single i 1)‖ ≤ ‖fderiv ℝ (L w) x‖ := by
      simpa only [Pi.norm_single, norm_one, mul_one] using
        (fderiv ℝ (L w) x).le_opNorm (Pi.single i 1)
    exact (norm_le_pi_norm _ j).trans (axis.trans
      ((w.bound.localBound y _ (mem_ball.mp hx)).grad x (mem_closedBall.mpr le_rfl))))

@[simp] theorem chartGaugePartialCLM_apply (w : WeightedC2 P p ν α δ)
    (y : Resolved) {x : E} (hx : x ∈ ball (p y).center δ) (i j : Fin 4) :
    chartGaugePartialCLM P (p:=p) ν α y hx i j w =
      partialDeriv (fun z => chartGauge w y z j) i x := by
  simp only [chartGauge, Pi.smul_apply, smul_eq_mul, partial_scale]
  exact congrArg (((p y).scale P ^ (ν+1))⁻¹ * ·)
    (linear_partial (ContinuousLinearMap.proj j : E →L[ℝ] ℝ)
      ((w.patch_regular y hx).differentiableAt (by norm_num)) i).symm

end Ricci5.Kummer.RealGeometry
