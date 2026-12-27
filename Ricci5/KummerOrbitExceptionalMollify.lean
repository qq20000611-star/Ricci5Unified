import Ricci5.KummerOrbitExceptionalSystem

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}
open scoped Convolution
open ContinuousLinearMap QuatCalc

def smoothTwo (w : C2 → Two) (κ : C2 → ℝ) :=
  w ⋆[(lsmul ℝ ℝ (E:=Two)).flip, windowHaar] κ

variable {w : C2 → Two} {κ : C2 → ℝ}

theorem smoothTwo_int (hw : LocallyIntegrable w windowHaar) (hs : Continuous κ)
    (hc : HasCompactSupport κ) (x : C2) :
    Integrable (fun y => κ (x-y) • w y) windowHaar :=
  hc.convolutionExists_right (lsmul ℝ ℝ (E:=Two)).flip hw hs x

theorem smoothTwo_regular (hw : LocallyIntegrable w windowHaar) (hs : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) : ContDiff ℝ ∞ (smoothTwo w κ) :=
  hc.contDiff_convolution_right (lsmul ℝ ℝ (E:=Two)).flip hw hs

theorem smoothTwo_component (hw : Integrable w windowHaar) (hs : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (L : Two →L[ℝ] ℝ) :
    (fun x => L (smoothTwo w κ x)) = chartMollify (fun y => L (w y)) κ := by
  funext x
  change L (∫ y, κ (x-y) • w y ∂windowHaar) = _
  rw [←L.integral_comp_comm (smoothTwo_int hw.locallyIntegrable hs.continuous hc x),chartMollify_eval]
  simp only [map_smul,smul_eq_mul,mul_comm]

theorem smoothTwo_derivative (hw : Integrable w windowHaar) (hs : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (x v : C2) :
    fderiv ℝ (smoothTwo w κ) x v = smoothTwo w (jetKernelDir κ v) x := by
  ext z
  let L := ContinuousAlternatingMap.apply ℝ C2 ℝ z
  have d := (smoothTwo_regular hw.locallyIntegrable hs hc).differentiable (by simp) x
  have ds : ContDiff ℝ ∞ (jetKernelDir κ v) :=
    (hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have e := congrArg (fun f : C2 → ℝ => fderiv ℝ f x v) (smoothTwo_component hw hs hc L)
  change fderiv ℝ (L ∘ smoothTwo w κ) x v = _ at e
  rw [fderiv_comp x L.differentiableAt d,L.fderiv,ContinuousLinearMap.comp_apply] at e
  exact e.trans ((chartMollify_derivative (L.integrable_comp hw).locallyIntegrable hs hc x v).trans
    (congrFun (smoothTwo_component hw ds (hc.fderiv_apply ℝ v) L) x).symm)

theorem smoothTwo_rate {S : Set C2} (hk : IsCompact S) (hw : WeakPatch S w)
    (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (x v b c : C2) :
    rate (alt (smoothTwo (S.indicator w) κ)) x v b c =
      -testRate S w (fun y => κ (x-y)) v b c := by
  let _ : IsFiniteMeasure (windowHaar.restrict S) := ⟨by simpa using hk.measure_lt_top (μ:=windowHaar)⟩
  have wi : Integrable (S.indicator w) windowHaar :=
    (integrable_indicator_iff (f:=w) (μ:=windowHaar) hk.measurableSet).mpr (hw.1.integrable (by norm_num))
  have d := (smoothTwo_regular wi.locallyIntegrable hs hc).differentiable (by simp) x
  have e : rate (alt (smoothTwo (S.indicator w) κ)) x v b c =
      (fderiv ℝ (smoothTwo (S.indicator w) κ) x v) ![b,c] :=
    fderiv_continuousAlternatingMap_apply_const_apply d _ _
  have ds : ContDiff ℝ ∞ (jetKernelDir κ v) :=
    (hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  let L := ContinuousAlternatingMap.apply ℝ C2 ℝ ![b,c]
  rw [e,smoothTwo_derivative wi hs hc]
  change L (smoothTwo _ _ _) = _
  rw [show L (smoothTwo (S.indicator w) (jetKernelDir κ v) x) = _ from
    congrFun (smoothTwo_component wi ds (hc.fderiv_apply ℝ v) L) x,
    chartMollify_eval,testRate,←integral_neg,←integral_indicator hk.measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy,indicator_of_mem hy,reflected_kernel_deriv hs,mul_neg,neg_neg]
    rfl
  · simp [hy]

theorem WeakPatch.smooth_closed {S : Set C2} (hw : WeakPatch S w) (hk : IsCompact S)
    (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) {x : C2}
    (sub : tsupport (fun y => κ (x-y)) ⊆ S) :
    extDeriv (smoothTwo (S.indicator w) κ) x = 0 := by
  let _ : IsFiniteMeasure (windowHaar.restrict S) := ⟨by simpa using hk.measure_lt_top (μ:=windowHaar)⟩
  have wi : Integrable (S.indicator w) windowHaar :=
    (integrable_indicator_iff (f:=w) (μ:=windowHaar) hk.measurableSet).mpr (hw.1.integrable (by norm_num))
  have d := (smoothTwo_regular wi.locallyIntegrable hs hc).differentiable (by simp) x
  ext z
  let a := z 0
  let b := z 1
  let c := z 2
  have u : (0:Fin 3).removeNth ![a,b,c]=![b,c] := by funext j; fin_cases j <;> rfl
  have v : (1:Fin 3).removeNth ![a,b,c]=![a,c] := by funext j; fin_cases j <;> rfl
  have t : (2:Fin 3).removeNth ![a,b,c]=![a,b] := by funext j; fin_cases j <;> rfl
  rw [show z = ![a,b,c] by funext j; fin_cases j <;> rfl,extDeriv_apply d,Fin.sum_univ_three]
  have law : cyclicRate (smoothTwo (S.indicator w) κ) a b c x = 0 := by
    simp only [cyclicRate,smoothTwo_rate hk hw hs hc]
    rw [neg_sub_neg,←neg_sub,←neg_add,neg_eq_zero]
    exact hw.2 _ (hs.comp (contDiff_const.sub contDiff_id)) sub a b c
  simpa [u,v,t,sub_eq_add_neg] using! law

end Ricci5.Kummer.Forms.IndependentMarking
