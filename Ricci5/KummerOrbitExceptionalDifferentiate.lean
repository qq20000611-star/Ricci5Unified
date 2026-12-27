import Ricci5.KummerOrbitExceptionalGain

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

open QuatCalc
variable {S T : Set C2} {U F W : C2 → Two} {φ : C2 → ℝ} {v : C2}

def FieldDerivative (F : C2 → Two) (v : C2) (W : C2 → Two) : Prop :=
  ∀ L : Two →L[ℝ] ℝ, ChartWeakDerivative (fun x => L (F x)) v (fun x => L (W x))

theorem testRate_global (sub : tsupport φ ⊆ S) (W : C2 → Two) (a b c : C2) :
    testRate S W φ a b c = ∫ x, alt W x b c * jetKernelDir φ a x ∂windowHaar := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [fderiv_of_notMem_tsupport ℝ (mt (@sub x) hx)]

theorem FieldDerivative.patch (d : FieldDerivative F v W) (mw : MemLp W 2 windowHaar)
    (hk : IsCompact S) (st : S ⊆ T) (eq : EqOn F U S) (cl : DistributionClosed T U) :
    WeakPatch S W := by
  refine ⟨mw.restrict S,?_⟩
  intro φ hs sub a b c
  have hc : HasCompactSupport φ := hk.of_isClosed_subset (isClosed_tsupport _) sub
  have ss : tsupport (jetKernelDir φ v) ⊆ S :=
    (tsupport_fderiv_apply_subset ℝ (f:=φ) v).trans sub
  have law (i j k : C2) :
      testRate T U (jetKernelDir φ v) i j k = -testRate S W φ i j k := by
    rw [testRate_global (ss.trans st),←testRate_global ss]
    have replace : testRate S U (jetKernelDir φ v) i j k =
        testRate S F (jetKernelDir φ v) i j k := by
      apply setIntegral_congr_fun hk.measurableSet
      intro x hx
      change U x ![j,k] * _ = F x ![j,k] * _
      rw [eq hx]
    rw [replace,testRate_global ss,testRate_global sub]
    simp_rw [chartDir_commute hs v i]
    exact (d (ContinuousAlternatingMap.apply ℝ C2 ℝ ![j,k])).2
      (jetKernelDir φ i) (chartDir_smooth hs i) (hc.fderiv_apply ℝ i)
  have z := cl _ (chartDir_smooth hs v) (ss.trans st) a b c
  rw [law,law,law] at z
  linarith only [z]

end Ricci5.Kummer.Forms.IndependentMarking
