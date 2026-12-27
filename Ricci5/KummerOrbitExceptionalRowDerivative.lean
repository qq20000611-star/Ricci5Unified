import Ricci5.KummerOrbitExceptionalComponents

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

variable {ι : Type} [Fintype ι] {n : ℕ} {i : Fin 4} {a f g : ι → C2 → ℝ}

theorem differentiate_rows (hf : ∀ k, ChartOrder n (f k) ∧ HasCompactSupport (f k))
    (dg : ∀ k, ChartWeakDerivative (f k) (tangentBasis i) (g k))
    (ha : ∀ k, ContDiff ℝ (n+1 : ℕ) (a k) ∧ HasCompactSupport (a k))
    (h : ChartOrder (n+1) (fun x => ∑ k, a k x * f k x)) :
    ChartOrder n (fun x => ∑ k, a k x * g k x) := by
  let v := tangentBasis i
  have d := ChartWeakDerivative.sum (f:=fun k => a k * f k)
    (g:=fun k => chartProductDir (a k) (f k) (g k) v)
    (fun k => ((ha k).1.continuous.memLp_top_of_hasCompactSupport
      (ha k).2 windowHaar).mul (hf k).1.mem)
    (fun k => (dg k).mul_c1 (hf k).1.mem (hf k).2
      ((ha k).1.of_le (by norm_cast;omega)) (ha k).2)
  have hd := h.derivative (i:=i) d
  have low (k) : ChartOrder n (jetKernelDir (a k) v * f k) :=
    (hf k).1.mul_finite (hf k).2
      (((ha k).1.fderiv_right (m:=n) (by simp)).clm_apply contDiff_const)
      ((ha k).2.fderiv_apply ℝ v)
  have z := hd.add ((chartOrder_sum low).scale (-1))
  apply z.congr_ae
  filter_upwards with x
  simp only [Pi.add_apply,Pi.mul_apply,chartProductDir,jetKernelDir,Finset.sum_add_distrib]
  ring

end Ricci5.Kummer.Forms.IndependentMarking
