import Ricci5.KummerWeakChartTransfer

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The four local first-order equations with the actual variable coefficients.
No smoothness of the unknown one-form is used in passing between frames. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

def chartFluxPair (V : RealFlux) (i : ChartIndex) (x : C2) (ξ : ChartDual) :=
  ∑ k, fluxChart V i k x * ξ (tangentBasis k)

def chartWedgePair (M : IndependentMarking) (a : RealCovector) (k : Fin 3)
    (i : ChartIndex) (x : C2) (ξ : ChartDual) :=
  wedgeBracket (M.blockForm i x k) ξ (covChart a i x) / (2 * Complex.normSq i.areaCoefficient)

theorem scalar_to_chart (M : IndependentMarking) {g : GaugeMetric} {a : RealCovector}
    {f : Resolved → ℝ} {c : ℝ} (h : M.WeakScalar g a f c)
    (hq : Continuous (fun y => (f y - c) * M.volumeFactor y))
    {y : Resolved} (F : SurfaceFrame y) [Nonempty F.index.domain] :
    M.ChartWeakIdentity F.index (fun y => (f y - c) * M.volumeFactor y)
      (chartFluxPair (M.dualFlux g a) F.index) := by
  let V := M.dualFlux g a
  apply M.transport_weak_chart F _ hq (fun r => fluxTest M.atlas r.val V) _ h
  · intro r z hz
    change chartTest M.atlas r.val z (realFrame (M.atlas.frame z) (V z)) = 0
    rw [chartTest_off _ hz]
    rfl
  · intro x
    simp [chartFluxPair]
  · intro r x hx
    let p : F.index.domain := ⟨x,F.index.chart_target ▸ hx.1⟩
    let G := F.index.atParam p
    have e : F.chart.symm x = F.index.param p := F.index.chart_symm_param p
    rw [e,fluxTest_frame M.atlas r.property V G]
    let ξ := fderiv ℝ (inCoordinates G r.val) G.parameter.val
    change ξ (realFrame G (V _)) = chartFluxPair V G.index G.parameter.val ξ
    have b := congrArg ξ (tangentBasis.sum_repr (realFrame G (V _)))
    simp only [map_sum,map_smul,smul_eq_mul] at b
    simp only [chartFluxPair,flux_eval]
    exact b.symm

theorem test_at_covector (P : BackgroundScale) (a : RealCovector) (z : Resolved) :
    ∃ j : Probe, scalarDifferential P j.val z = a z := by
  let G := P.frame z
  obtain ⟨b,hb,eq⟩ := test_gradient G (covChart a G.index G.parameter.val)
  refine ⟨⟨b,hb⟩,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ (inCoordinates G b) G.parameter.val (realFrame G v) = _
  rw [eq,covChart_eval,ContinuousLinearEquiv.symm_apply_apply]

theorem singleRow_density (M : IndependentMarking) (a : RealCovector)
    (r : Probe) (k : Fin 3) (z : Resolved) :
    let F := M.atlas.frame z
    M.dualDensity (singleRow k r.val) a z =
      M.chartWedgePair a k F.index F.parameter.val (chartTest M.atlas r.val z) := by
  intro F
  unfold dualDensity
  dsimp only
  rw [Finset.sum_eq_single k]
  · simp only [singleRow,ite_true,chartWedgePair,F]
  · intro i _ n
    simp [singleRow,n,chartTest,inCoordinates,Function.comp_def]
  · simp

theorem singleRow_in_chart (M : IndependentMarking) (a : RealCovector) (r : Probe) (k : Fin 3)
    {z : Resolved} (G : SurfaceFrame z) (ht : z ∈ G.index.active M.atlas.S) :
    M.dualDensity (singleRow k r.val) a z =
      M.chartWedgePair a k G.index G.parameter.val (fderiv ℝ (inCoordinates G r.val) G.parameter.val) := by
  let F := M.atlas.frame z
  obtain ⟨j,hj⟩ := test_at_covector M.atlas a z
  have d (L : SurfaceFrame z) : covChart a L.index L.parameter.val =
      fderiv ℝ (inCoordinates L j.val) L.parameter.val := by
    rw [←scalarDifferential_eval M.atlas j.property L]
    apply ContinuousLinearMap.ext
    intro v
    rw [covChart_eval,covChart_eval,hj]
  rw [M.singleRow_density]
  change M.chartWedgePair a k F.index F.parameter.val (fderiv ℝ (inCoordinates F r.val) F.parameter.val) = _
  unfold chartWedgePair
  rw [d F,d G,←M.jacobian_in_frame r.property j.property k F (M.atlas.frame_active z),
    ←M.jacobian_in_frame r.property j.property k G ht]

theorem row_to_chart (M : IndependentMarking) {a : RealCovector} {u : Resolved → Period}
    (h : M.WeakEquation u a) (hu : SmoothRows u) (k : Fin 3)
    {y : Resolved} (F : SurfaceFrame y) [Nonempty F.index.domain] :
    M.ChartWeakIdentity F.index (fun z => -u z k) (M.chartWedgePair a k F.index) := by
  apply M.transport_weak_chart F (fun z => -u z k) (hu k).continuous.neg
    (fun r => M.dualDensity (singleRow k r.val) a)
  · intro r
    obtain ⟨hi,e⟩ := h _ (singleRow_smooth k r.property)
    rw [singleRow_pair] at e
    refine ⟨hi,?_⟩
    simp only [mul_neg,integral_neg]
    rw [e,neg_neg]
  · intro r z hz
    rw [M.singleRow_density]
    simp [chartTest_off M.atlas hz,chartWedgePair]
  · intro x
    simp [chartWedgePair]
  · intro r x hx
    let p : F.index.domain := ⟨x,F.index.chart_target ▸ hx.1⟩
    let G := F.index.atParam p
    have e : F.chart.symm x = F.index.param p := F.index.chart_symm_param p
    have ht : F.chart.symm x ∈ F.index.active M.atlas.S := hx.2
    rw [e] at ht ⊢
    exact M.singleRow_in_chart a r k G ht

end Ricci5.Kummer.Forms.IndependentMarking
