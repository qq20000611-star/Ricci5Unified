import Ricci5.KummerOrbitCoupledPatch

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

set_option synthInstance.maxHeartbeats 160000
local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
open scoped Convolution
open ContinuousLinearMap QuatCalc

def smoothTriple (w : C2 → ChartTriple) (κ : C2 → ℝ) :=
  w ⋆[(lsmul ℝ ℝ (E:=ChartTriple)).flip, windowHaar] κ

variable {w : C2 → ChartTriple} {κ : C2 → ℝ}

theorem smoothTriple_int (hw : LocallyIntegrable w windowHaar) (hs : Continuous κ)
    (hc : HasCompactSupport κ) (x : C2) :
    Integrable (fun y => κ (x-y) • w y) windowHaar :=
  hc.convolutionExists_right (lsmul ℝ ℝ (E:=ChartTriple)).flip hw hs x

theorem smoothTriple_regular (hw : LocallyIntegrable w windowHaar) (hs : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) : ContDiff ℝ ∞ (smoothTriple w κ) :=
  hc.contDiff_convolution_right (lsmul ℝ ℝ (E:=ChartTriple)).flip hw hs

theorem smoothTriple_component (hw : Integrable w windowHaar) (hs : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (L : ChartTriple →L[ℝ] ℝ) :
    (fun x => L (smoothTriple w κ x)) = chartMollify (fun y => L (w y)) κ := by
  funext x
  change L (∫ y, κ (x-y) • w y ∂windowHaar) = _
  rw [←L.integral_comp_comm (smoothTriple_int hw.locallyIntegrable hs.continuous hc x),chartMollify_eval]
  simp only [map_smul,smul_eq_mul,mul_comm]

theorem smoothTriple_derivative (hw : Integrable w windowHaar) (hs : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (x v : C2) :
    fderiv ℝ (smoothTriple w κ) x v = smoothTriple w (jetKernelDir κ v) x := by
  funext j
  ext z
  let L := (ContinuousAlternatingMap.apply ℝ C2 ℝ z).comp (ContinuousLinearMap.proj j : ChartTriple →L[ℝ] Two)
  have d := (smoothTriple_regular hw.locallyIntegrable hs hc).differentiable (by simp) x
  have ds : ContDiff ℝ ∞ (jetKernelDir κ v) :=
    (hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have e := congrArg (fun f : C2 → ℝ => fderiv ℝ f x v) (smoothTriple_component hw hs hc L)
  change fderiv ℝ (L ∘ smoothTriple w κ) x v = _ at e
  rw [fderiv_comp x L.differentiableAt d,L.fderiv,ContinuousLinearMap.comp_apply] at e
  exact e.trans ((chartMollify_derivative (L.integrable_comp hw).locallyIntegrable hs hc x v).trans
    (congrFun (smoothTriple_component hw ds (hc.fderiv_apply ℝ v) L) x).symm)

theorem smoothTriple_bound (hw : Integrable w windowHaar) (hs : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (x : C2) :
    ‖smoothTriple w κ x‖ ≤ chartMollify (fun y => ‖w y‖) (jetKernelCost κ) x := by
  obtain ⟨ct,cp,_⟩ := jetKernelCost_properties hs hc
  have it := chartMollify_int hw.norm.locallyIntegrable ct cp x
  change ‖∫ y, κ (x-y) • w y ∂windowHaar‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (smoothTriple_int hw.locallyIntegrable hs.continuous hc x).norm it
  intro y
  dsimp only
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)


theorem smoothTriple_row (hw : Integrable w windowHaar) (hs : Continuous κ)
    (hc : HasCompactSupport κ) (j : Fin 3) :
    (fun x => smoothTriple w κ x j) = smoothTwo (fun y => w y j) κ := by
  funext x
  let L : ChartTriple →L[ℝ] Two := ContinuousLinearMap.proj j
  change L (∫ y, κ (x-y) • w y ∂windowHaar) = ∫ y, κ (x-y) • L (w y) ∂windowHaar
  rw [←L.integral_comp_comm (smoothTriple_int hw.locallyIntegrable hs hc x)]
  simp only [map_smul]


end Ricci5.Kummer.Forms.IndependentMarking
