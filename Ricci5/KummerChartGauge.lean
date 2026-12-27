import Ricci5.KummerAreaGauge
import Ricci5.KummerPatchReadings
import Ricci5.KummerPhysicalHomogeneity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In a fixed normalized chart a metric is multiplied by s⁻² after
pullback. The covector to be raised by this metric must carry that
same factor. This removes the entire s^(ν+1) from the rough equation. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ b : ℝ}

def chartGauge (w : WeightedC2 P p ν α δ) (y : Resolved) : E → E :=
  ((p y).scale P ^ (ν+1))⁻¹ • (p y).read P ν (WeightedC2.toForm w)

theorem chartGauge_regular (w : WeightedC2 P p ν α δ) (y : Resolved) {x : E}
    (hx : x ∈ ball (p y).center δ) : ContDiffAt ℝ 2 (chartGauge w y) x :=
  contDiffAt_const.smul (w.patch_regular y hx)

theorem chartGauge_unweight (w : WeightedC2 P p ν α δ) {y : Resolved}
    (h : (p y).valid P y δ) :
    chartGauge w y = ((p y).scale P)⁻¹ • (p y).unweighted P (WeightedC2.toForm w) := by
  have hp := Real.rpow_pos_of_pos h.scale_pos ν
  funext x
  simp only [chartGauge,SchauderPatch.read_as_smul,Pi.smul_apply,smul_smul,
    Real.rpow_add h.scale_pos,Real.rpow_one,_root_.mul_inv_rev, mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]

theorem chartGauge_equation {w : WeightedC2 P p ν α δ} (h : RadialGaugeEquation b w)
    {y : Resolved} (valid : (p y).valid P y δ) {x : E} (hx : x ∈ ball (p y).center δ) :
    roughOne (areaPath P p b y) (chartGauge w y) x =
      bianchi (areaPath P p b y) (areaRate P (p y) b) x := by
  rw [chartGauge,Physical.rough_smul,h y x hx,smul_smul,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos valid.scale_pos _).ne',one_smul]

end Ricci5.Kummer.RealGeometry
