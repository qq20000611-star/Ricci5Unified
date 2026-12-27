import Ricci5.KummerFlatWindowIntegral
import Ricci5.KummerFiveManifold
import Ricci5.KummerResolutionMeasure
import Mathlib.MeasureTheory.Function.Jacobian

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Jacobian of a change to a regular window and the null exceptional plane. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open private complex_det_area from Ricci5.KummerMarkingJacobian

theorem window_jacobian (i : ChartIndex) (t : Torus)
    [Nonempty i.domain] [Nonempty (ChartIndex.window t).domain] {x : C2}
    (hx : x ∈ i.chart.target) (hy : i.chart.symm x ∈ (ChartIndex.window t).chart.source) :
    (fderiv ℝ ((ChartIndex.window t).chart ∘ i.chart.symm) x).det =
      Complex.normSq i.areaCoefficient := by
  let j := ChartIndex.window t
  let p : i.domain := ⟨x,i.chart_target ▸ hx⟩
  obtain ⟨q,hq⟩ := j.source_rep hy
  have he : i.param p = j.param q := (i.chart_symm_param p).symm.trans hq.symm
  have hd := (atlas_change_analytic i.mem_atlas j.mem_atlas hx hy).differentiableAt (by simp)
  let D := fderiv ℂ (j.chart ∘ i.chart.symm) x
  have h := atlas_area_compatible i j p q he (1,0) (0,1)
  rw [ChartIndex.area_formula,ChartIndex.area_formula] at h
  change 1 * area (D (1,0)) (D (0,1)) = i.areaCoefficient * area (1,0) (0,1) at h
  rw [one_mul,show area (1,0) (0,1) = 1 by simp [area],mul_one] at h
  rw [hd.fderiv_restrictScalars ℝ]
  change (D.toLinearMap.restrictScalars ℝ).det = _
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,complex_det_area,h]

theorem window_change_measure (i : ChartIndex) (t : Torus)
    [Nonempty i.domain] [Nonempty (ChartIndex.window t).domain]
    {s : Set C2} (hs : MeasurableSet s) (ht : s ⊆ i.chart.target)
    (hu : MapsTo i.chart.symm s (ChartIndex.window t).chart.source) :
    windowHaar (((ChartIndex.window t).chart ∘ i.chart.symm) '' s) =
      ENNReal.ofReal (Complex.normSq i.areaCoefficient) * windowHaar s := by
  let j := ChartIndex.window t
  let f := j.chart ∘ i.chart.symm
  have diff (x) (hx : x ∈ s) : HasFDerivWithinAt f (fderiv ℝ f x) s x :=
    ((((atlas_change_analytic i.mem_atlas j.mem_atlas (ht hx) (hu hx)).differentiableAt
      (by simp)).restrictScalars ℝ).hasFDerivAt).hasFDerivWithinAt
  have inj : InjOn f s := j.chart.injOn.comp (i.chart.symm.injOn.mono ht) hu
  rw [←lintegral_abs_det_fderiv_eq_addHaar_image windowHaar hs diff inj]
  calc
    _ = ∫⁻ _ in s, ENNReal.ofReal (Complex.normSq i.areaCoefficient) ∂windowHaar := by
      apply setLIntegral_congr_fun hs
      intro x hx
      dsimp only [f,j]
      rw [window_jacobian i t (ht hx) (hu hx),abs_of_nonneg (Complex.normSq_nonneg _)]
    _ = _ := by rw [setLIntegral_const]

theorem exceptional_plane_null : windowHaar {x : C2 | x.2 = 0} = 0 := by
  let S := LinearMap.ker (LinearMap.snd ℝ ℂ ℂ)
  have h : S ≠ ⊤ := by
    intro e
    have a : ((0,1) : C2) ∈ S := e.symm ▸ Submodule.mem_top
    exact one_ne_zero (show (1 : ℂ) = 0 from a)
  exact Measure.addHaar_submodule windowHaar S h

end Ricci5.Kummer.Forms.IndependentMarking
