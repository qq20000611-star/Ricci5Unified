import Ricci5.KummerLocalCoordinateField
import Ricci5.KummerCovectorTest

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A smooth intrinsic covector yields a smooth one-form on all
the original charts of the Kummer resolution. -/
noncomputable section
open Bundle Manifold Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.L2
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight HodgeAffine Concentration
variable {g : SmoothRiemannianMetric realModel Resolved}

theorem read_chart_eval (T : SmoothCcTensor g 0 1) (i : ChartIndex) [Nonempty i.domain]
    (p : i.domain) (v : C2) :
    (covPair (representative (readForm T) i p.val) v).re =
      readReal T (i.param p) (coordinateField i v (i.param p)) := by
  rw [representative_at,chart_eval,coordinateField_value,← read_eval]
  have e : (i.atParam p).components.symm v =
      complexTangent (i.param p) ((realFrame (i.atParam p)).symm v) := by
    apply (i.atParam p).components.injective
    rw [complexTangent_in_chart,ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [e]

theorem read_chart_component (T : SmoothCcTensor g 0 1) (i : ChartIndex)
    (p : i.domain) (v : C2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (covPair (representative (readForm T) i z) v).re) p.val := by
  letI : Nonempty i.domain := ⟨p⟩
  have f := field_eval_smooth T (i.param p) _ (coordinateField_smooth i v p)
  rw [← i.chart_symm_param p] at f
  have c : ContMDiffAt complexCoordinatesModel realModel (⊤ : ℕ∞) i.chart.symm p.val :=
    (realChart_symm_smooth (i.atParam p)).contMDiffAt
      (i.chart.open_target.mem_nhds (by rw [i.chart_target]; exact p.property))
  apply (f.comp p.val c).contDiffAt.congr_of_eventuallyEq
  filter_upwards [i.domain_open.mem_nhds p.property] with z hz
  let q : i.domain := ⟨z,hz⟩
  change (covPair (representative (readForm T) i q.val) v).re =
    readReal T (i.chart.symm q.val) (coordinateField i v (i.chart.symm q.val))
  rw [i.chart_symm_param,read_chart_eval]

theorem read_smooth (T : SmoothCcTensor g 0 1) : SmoothInCharts (readForm T) := by
  intro i x hx
  have d := read_chart_component T i ⟨x,hx⟩
  let U := representative (readForm T) i
  have a : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (U z).1.re) x := by
    simpa only [U,covPair,mul_one,mul_zero,add_zero] using d (1,0)
  have b : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (U z).1.im) x := by
    simpa [U,covPair] using (d (Complex.I,0)).neg
  have c : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (U z).2.re) x := by
    simpa only [U,covPair,mul_one,mul_zero,zero_add] using d (0,1)
  have e : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (U z).2.im) x := by
    simpa [U,covPair] using (d (0,Complex.I)).neg
  have h1 := Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x (a.prodMk b)
  have h2 := Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x (c.prodMk e)
  exact (h1.prodMk h2).contDiffWithinAt

end Ricci5.Kummer.RealGeometry
