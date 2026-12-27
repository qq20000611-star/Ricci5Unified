import Ricci5.KummerWeakChartL2

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A local matrix for the metric row of the distributional symbol. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

def fluxMatrixRow (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (i : ChartIndex) (x : C2) (ξ η : ChartDual) :=
  ∑ k, ξ (tangentBasis k) *
    chartFluxPair (M.dualFlux g (scalarDifferential M.atlas (H k).val)) i x η

theorem chartFlux_eval (V : RealFlux) {z : Resolved} (F : SurfaceFrame z) (ξ : ChartDual) :
    chartFluxPair V F.index F.parameter.val ξ = ξ (realFrame F (V z)) := by
  have e := congrArg ξ (tangentBasis.sum_repr (realFrame F (V z)))
  simp only [map_sum,map_smul,smul_eq_mul] at e
  simp only [chartFluxPair,flux_eval]
  exact e

theorem fluxMatrix_frame (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    {z : Resolved} (F : SurfaceFrame z)
    (co : ∀ k, covChart (scalarDifferential M.atlas (H k).val) F.index F.parameter.val =
      (tangentBasis.coord k).toContinuousLinearMap)
    (ξ : ChartDual) (a : RealCovector) :
    M.fluxMatrixRow g H F.index F.parameter.val ξ (covChart a F.index F.parameter.val) =
      chartFluxPair (M.dualFlux g a) F.index F.parameter.val ξ := by
  unfold fluxMatrixRow
  conv_rhs => unfold chartFluxPair
  apply Finset.sum_congr rfl
  intro k _
  rw [chartFlux_eval,covChart_eval,ContinuousLinearEquiv.symm_apply_apply,M.gauge_symm,flux_eval,mul_comm]
  have e := DFunLike.congr_fun (co k) (realFrame F (M.dualFlux g a z))
  rw [covChart_eval,ContinuousLinearEquiv.symm_apply_apply] at e
  exact congrArg (fun t => t * ξ (tangentBasis k)) e

theorem fluxMatrix_near (M : IndependentMarking) (g : GaugeMetric)
    {z : Resolved} (F : SurfaceFrame z) :
    ∃ H : GaugeFrame, ∀ᶠ x in 𝓝 F.parameter.val, ∀ ξ a,
      M.fluxMatrixRow g H F.index x ξ (covChart a F.index x) =
        chartFluxPair (M.dualFlux g a) F.index x ξ := by
  let w (k : Fin 4) : ChartDual := (tangentBasis.coord k).toContinuousLinearMap
  choose f hf df using fun k => local_coordinate_probe F (w k)
  let H : GaugeFrame := fun k => ⟨f k,hf k⟩
  have co (k) : ∀ᶠ x in 𝓝 F.parameter.val,
      covChart (scalarDifferential M.atlas (H k).val) F.index x = w k := by
    filter_upwards [scalarDifferential_germ M.atlas (hf k) F,df k] with x hx ex
    exact hx.trans ex
  refine ⟨H,?_⟩
  filter_upwards [F.index.domain_open.mem_nhds F.parameter.property,eventually_all.mpr co] with x hx e
  exact M.fluxMatrix_frame g H (F.index.atParam ⟨x,hx⟩) e

theorem chart_symbol_nonzero (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) {z : Resolved} (F : SurfaceFrame z)
    (ξ : ChartDual) (a : RealCovector) (hx : ξ ≠ 0) (ha : covChart a F.index F.parameter.val ≠ 0)
    (e : chartFluxPair (M.dualFlux g a) F.index F.parameter.val ξ = 0)
    (w : ∀ k, M.chartWedgePair a k F.index F.parameter.val ξ = 0) : False := by
  let η := covChart a F.index F.parameter.val
  let v := realFrame F (M.dualFlux g a z)
  have ne : a z ≠ 0 := by
    intro hz
    apply ha
    apply ContinuousLinearMap.ext
    intro u
    rw [covChart_eval,hz]
    rfl
  have hv : η v ≠ 0 := by
    unfold η v
    rw [covChart_eval,ContinuousLinearEquiv.symm_apply_apply]
    exact (M.dualFlux_positive h g a z ne).ne'
  have zero : ξ v = 0 := (chartFlux_eval _ F ξ).symm.trans e
  have hz := M.simple_pairRows_kernel F.index F.parameter.val ξ η (funext w)
  apply hx
  apply ContinuousLinearMap.ext
  intro u
  have b := DFunLike.congr_fun hz ![u,v]
  rw [simpleTwo_eval,zero,zero_mul,sub_zero] at b
  exact (mul_eq_zero.mp b).resolve_right hv

def chartSymbolSize (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (i : ChartIndex) (x : C2) (ξ η : ChartDual) :=
  |M.fluxMatrixRow g H i x ξ η| + ∑ k,
    |wedgeBracket (M.blockForm i x k) ξ η / (2 * Complex.normSq i.areaCoefficient)|

theorem chartSymbolSize_pos (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (H : GaugeFrame) {z : Resolved} (F : SurfaceFrame z)
    (coeff : ∀ ξ a, M.fluxMatrixRow g H F.index F.parameter.val ξ (covChart a F.index F.parameter.val) =
        chartFluxPair (M.dualFlux g a) F.index F.parameter.val ξ)
    {ξ η : ChartDual} (hx : ξ ≠ 0) (hy : η ≠ 0) :
    0 < M.chartSymbolSize g H F.index F.parameter.val ξ η := by
  obtain ⟨f,hf,ef⟩ := test_gradient F η
  let a := scalarDifferential M.atlas f
  have ea : covChart a F.index F.parameter.val = η :=
    (scalarDifferential_eval M.atlas hf F).trans ef
  rw [←ea,chartSymbolSize,coeff]
  change 0 < |chartFluxPair (M.dualFlux g a) F.index F.parameter.val ξ| +
    ∑ k, |M.chartWedgePair a k F.index F.parameter.val ξ|
  have nn : ∀ k ∈ Finset.univ, 0 ≤ |M.chartWedgePair a k F.index F.parameter.val ξ| :=
    fun k _ => abs_nonneg _
  by_contra! le
  have z := le_antisymm le (add_nonneg (abs_nonneg _) (Finset.sum_nonneg nn))
  obtain ⟨e,w⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (Finset.sum_nonneg nn)).mp z
  exact M.chart_symbol_nonzero h g F ξ a hx (by rw [ea]; exact hy) (abs_eq_zero.mp e)
    (fun k => abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nn).mp w k (Finset.mem_univ _)))

end Ricci5.Kummer.Forms.IndependentMarking
