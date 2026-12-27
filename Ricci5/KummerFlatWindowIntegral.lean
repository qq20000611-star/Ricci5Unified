import Ricci5.KummerClosedWedgeStokes
import Ricci5.KummerCapacityCharts
import Ricci5.KummerCoordinateBasis

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The unit-mass flat measure has two sheets over a regular window. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open Hopf Metric FlatHodge
open private cover cover_preserves wrap_preserves cube circle_norm from Ricci5.KummerGlobalVolume

def windowLinear : Source ≃L[ℝ] C2 := RealCoordinates.components.symm.toContinuousLinearEquiv

def windowHaar : Measure C2 := (volume : Measure Source).map windowLinear

instance : windowHaar.IsAddHaarMeasure := windowLinear.isAddHaarMeasure_map volume

private theorem sheet_eq (t : Torus) (F : Resolved → ℝ)
    (hs : ∀ y, y ∉ range (windowParam t) → F y = 0) (u : Torus) :
    let g := (ball t (regularRadius t)).indicator (F ∘ cover)
    F (cover u) = g u + g (-u) := by
  classical
  intro g
  have neg : cover (-u) = cover u := congrArg (lift Hopf.north)
    (Quotient.sound (show signSetoid.r (-u) u from Or.inr rfl))
  by_cases h : u ∈ ball t (regularRadius t)
  · have hn : -u ∉ ball t (regularRadius t) := fun a => no_sign_in_window a h rfl
    simp [g,h,hn]
  by_cases hn : -u ∈ ball t (regularRadius t)
  · simp [g,h,hn,neg]
  have off : cover u ∉ range (windowParam t) := by
    rintro ⟨p,e⟩
    have e' : baseWindow t p.val = quotientPoint u := congrArg blowdown e
    rcases (Quotient.exact e' :
      signSetoid.r (t+wrap (pair p.val.1 p.val.2)) u) with a|a
    · exact h (a ▸ in_window t p)
    · exact hn (a ▸ in_window t p)
  simp [g,h,hn,hs _ off]

private theorem sheet_integral (t : Torus) (F : Resolved → ℝ)
    (hi : Integrable F flatMeasure)
    (hs : ∀ y, y ∉ range (windowParam t) → F y = 0) :
    let g := (ball t (regularRadius t)).indicator (F ∘ cover)
    (∫ y, F y ∂flatMeasure) = 2 * ∫ v in cube, g (t+wrap v) := by
  intro g
  have ig : Integrable g volume :=
    (cover_preserves.integrable_comp_of_integrable hi).indicator measurableSet_ball
  let : (volume : Measure UnitAddCircle).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  have ineg : Integrable (fun u => g (-u)) volume :=
    (Measure.measurePreserving_neg _).integrable_comp_of_integrable ig
  have mp : MeasurePreserving (fun v => t+wrap v) (volume.restrict cube) volume :=
    (measurePreserving_add_left volume t).comp wrap_preserves
  calc
    _ = ∫ u, F (cover u) := by
      rw [← cover_preserves.map_eq] at hi ⊢
      exact integral_map cover_preserves.measurable.aemeasurable hi.aestronglyMeasurable
    _ = ∫ u, g u + g (-u) := integral_congr_ae (Eventually.of_forall (sheet_eq t F hs))
    _ = 2 * ∫ u, g u := by rw [integral_add ig ineg,integral_neg_eq_self,two_mul]
    _ = _ := by
      congr 1
      have eq := integral_map mp.measurable.aemeasurable
        (show AEStronglyMeasurable g (Measure.map (fun v => t+wrap v) (volume.restrict cube)) by
          rw [mp.map_eq]; exact ig.aestronglyMeasurable)
      rwa [mp.map_eq] at eq


theorem flat_window_integral (t : Torus) {F : Resolved → ℝ} {W : C2 → ℝ}
    (hi : Integrable F flatMeasure)
    (hs : ∀ y, y ∉ range (windowParam t) → F y = 0)
    (hc : ∀ p : windowDomain t, F (windowParam t p) = W p.val)
    (hw : ∀ p, p ∉ windowDomain t → W p = 0) :
    (∫ y, F y ∂flatMeasure) = 2 * ∫ p, W p ∂windowHaar := by
  rw [sheet_integral t F hi hs]
  congr 1
  calc
    _ = ∫ v in cube, W (windowLinear v) := by
      apply setIntegral_congr_fun latticeCell_measurable
      intro v hv
      dsimp only
      have n := latticeCell_norm hv
      have eq : pair (windowLinear v).1 (windowLinear v).2 = v := pair_first_second v
      have iff : t + wrap v ∈ ball t (regularRadius t) ↔ windowLinear v ∈ windowDomain t := by
        change dist (t+wrap v) t < _ ↔ ‖toBasis (pair (windowLinear v).1 (windowLinear v).2)‖ < _
        rw [dist_eq_norm,add_sub_cancel_left,n,eq]
      by_cases h : windowLinear v ∈ windowDomain t
      · rw [indicator_of_mem (iff.mpr h),comp_apply]
        let p : windowDomain t := ⟨windowLinear v,h⟩
        have e : windowParam t p = cover (t+wrap v) := by
          apply eq_of_regular_blowdown (x:=windowParam t p) (y:=cover (t+wrap v)) (window_regular t p)
          change quotientPoint (t+wrap (pair (windowLinear v).1 (windowLinear v).2))=quotientPoint _
          rw [eq]
        rw [← e]
        exact hc p
      rw [indicator_of_notMem (mt iff.mp h),hw _ h]
    _ = ∫ v, W (windowLinear v) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro v hv
      apply hw
      intro h
      apply hv
      change ‖toBasis (pair (windowLinear v).1 (windowLinear v).2)‖ < regularRadius t at h
      rw [show pair (windowLinear v).1 (windowLinear v).2 = v from pair_first_second v] at h
      exact in_latticeCell (h.trans_le ((min_le_left _ _).trans (by norm_num)))
    _ = _ := (integral_map_equiv windowLinear.toHomeomorph.toMeasurableEquiv W).symm

end Ricci5.Kummer.Forms.IndependentMarking
