import Ricci5.KummerWeakPairing
import Ricci5.KummerNonlocalEnergy
import Ricci5.AxialMomentDistribution

/-! A weak axial moment operator with time-varying fibre coefficients
is an order-one term for the energy-space evolution. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology
namespace Ricci5.Parabolic
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev.Hs DifferentialGeometry.Integral.Measure Ricci5.PeriodMoments

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (q : SmoothRiemannianMetric (𝓡∂ n) M) {Z H : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (μ : Measure Z)

def weakMomentOperator (inL2 : DirichletHs q 0 →L[ℝ] Lp H 2 μ)
    (val dz : H1ComplDirichlet q →L[ℝ] Lp H 2 μ) (P A : Lp (H →L[ℝ] H) ⊤ μ) :
    DirichletHs q 0 →L[ℝ] DirichletHs q (-1) :=
  (dirichletHsNegOneEquivH1Dual q).symm.toContinuousLinearMap.comp
    ((axialWeakFeedback μ val dz P A).comp inL2)

theorem weakMomentOperator_test (inL2 : DirichletHs q 0 →L[ℝ] Lp H 2 μ)
    (val dz : H1ComplDirichlet q →L[ℝ] Lp H 2 μ) (P A : Lp (H →L[ℝ] H) ⊤ μ)
    (u : DirichletHs q 0) (φ : H1ComplDirichlet q) :
    dirichletHsNegOneEquivH1Dual q (weakMomentOperator q μ inL2 val dz P A u) φ =
      (∫ z, ⟪P z (inL2 u z), val φ z⟫_ℝ ∂μ) - ∫ z, ⟪A z (inL2 u z),dz φ z⟫_ℝ ∂μ := by
  change (dirichletHsNegOneEquivH1Dual q) ((dirichletHsNegOneEquivH1Dual q).symm _) φ=_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact axialWeakFeedback_apply μ val dz P A (inL2 u) φ

theorem weakMomentOperator_continuous (inL2 : DirichletHs q 0 →L[ℝ] Lp H 2 μ)
    (val dz : H1ComplDirichlet q →L[ℝ] Lp H 2 μ) :
    Continuous (fun p : Lp (H →L[ℝ] H) ⊤ μ × Lp (H →L[ℝ] H) ⊤ μ =>
      weakMomentOperator q μ inL2 val dz p.1 p.2) := by
  let M := (ContinuousLinearMap.id ℝ (H →L[ℝ] H)).holderL μ ⊤ 2 2
  let post := weakSpaceAssembly inL2 (dirichletHsNegOneEquivH1Dual q).symm.toContinuousLinearMap
  have both := post.continuous.comp
    ((weakPairAssembly val dz).continuous.comp ((M.continuous.comp continuous_fst).prodMk (M.continuous.comp continuous_snd)))
  apply both.congr
  intro x
  ext u
  rfl

def EnergyLower.ofWeakMoments {D : RealTimeInterval} (inL2 : DirichletHs q 0 →L[ℝ] Lp H 2 μ)
    (val dz : H1ComplDirichlet q →L[ℝ] Lp H 2 μ) (P A : ℝ → Lp (H →L[ℝ] H) ⊤ μ)
    (hp : ContinuousOn P D.regular) (ha : ContinuousOn A D.regular) : EnergyLower q D := by
  apply EnergyLower.ofContinuous q (fun t => weakMomentOperator q μ inL2 val dz (P t) (A t))
  exact Continuous.comp_continuousOn (f:=fun t => (P t,A t)) (weakMomentOperator_continuous q μ inL2 val dz) (hp.prodMk ha)

end Ricci5.Parabolic
