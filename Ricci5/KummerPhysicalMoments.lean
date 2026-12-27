import Ricci5.KummerWeakPairing
import Ricci5.KummerFibreAverage
import Ricci5.KummerSeedNonlocalEvolution
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletDirectionalDerivative

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Nonlocal terms on a compact manifold with boundary with its own
Riemannian volume and its own H¹ test derivative. Multipliers, tests,
and axial Gram coefficients appear separately. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology BigOperators
namespace Ricci5.Parabolic
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev.Hs DifferentialGeometry.Integral.Measure Ricci5.FibreAverage

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (q : SmoothRiemannianMetric (𝓡∂ n) M)
private abbrev μ := riemannianVolumeMeasure (I:=𝓡∂ n) (M:=M) q
abbrev TestField := Cₛ^∞⟮𝓡∂ n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡∂ n) : M → Type _)⟯

def weakFibreTerm (Y : TestField (n:=n) (M:=M)) (P A : Lp ℝ 2 (μ q) →L[ℝ] Lp ℝ 2 (μ q)) :
    DirichletHs q 0 →L[ℝ] DirichletHs q (-1) :=
  weakSpaceAssembly (dirichletHsZeroEquivL2 q).toContinuousLinearEquiv.toContinuousLinearMap
    (dirichletHsNegOneEquivH1Dual q).symm.toContinuousLinearMap
    (weakPairAssembly (H1ComplDirichletToLp q) (dirichletDirectionalDerivativeCLM q Y) (P,A))

theorem weakFibreTerm_test (Y : TestField (n:=n) (M:=M)) (P A : Lp ℝ 2 (μ q) →L[ℝ] Lp ℝ 2 (μ q))
    (u : DirichletHs q 0) (φ : H1ComplDirichlet q) :
    dirichletHsNegOneEquivH1Dual q (weakFibreTerm q Y P A u) φ =
      ⟪P (dirichletHsZeroEquivL2 q u),H1ComplDirichletToLp q φ⟫_ℝ -
      ⟪A (dirichletHsZeroEquivL2 q u),dirichletDirectionalDerivativeCLM q Y φ⟫_ℝ := by
  change (dirichletHsNegOneEquivH1Dual q) ((dirichletHsNegOneEquivH1Dual q).symm _) φ=_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

variable {Z : Type*} [MeasurableSpace Z] {baseMap : M → Z} (hp : Measurable baseMap)

structure MomentCoefficients (D : RealTimeInterval) where
  multiplier : ℝ → Lp ℝ ⊤ (μ q)
  gram : ℝ → Lp ℝ ⊤ ((μ q).map baseMap)
  test : ℝ → Lp ℝ ⊤ (μ q)
  multiplierContinuous : ContinuousOn multiplier D.regular
  gramContinuous : ContinuousOn gram D.regular
  testContinuous : ContinuousOn test D.regular

variable {D : RealTimeInterval}

def MomentCoefficients.op (c : MomentCoefficients q (baseMap:=baseMap) D) (t : ℝ) :=
  rankOne (μ q) hp (c.multiplier t) (c.gram t) (c.test t)

theorem MomentCoefficients.op_continuous (c : MomentCoefficients q (baseMap:=baseMap) D) :
    ContinuousOn (c.op q hp) D.regular := by
  let m := c.multiplierContinuous
  let g := c.gramContinuous
  let z := c.testContinuous
  unfold MomentCoefficients.op rankOne scalarMult
  fun_prop

theorem weakFibreTerm_continuous (Y : TestField (n:=n) (M:=M)) :
    let L := Lp ℝ 2 (μ q)
    Continuous (fun p : (L →L[ℝ] L) × (L →L[ℝ] L) => weakFibreTerm q Y p.1 p.2) := by
  intro L
  exact (weakSpaceAssembly (dirichletHsZeroEquivL2 q).toContinuousLinearEquiv.toContinuousLinearMap
    (dirichletHsNegOneEquivH1Dual q).symm.toContinuousLinearMap).continuous.comp
      (weakPairAssembly (H1ComplDirichletToLp q) (dirichletDirectionalDerivativeCLM q Y)).continuous

def EnergyLower.ofFibreMoments (Y : TestField (n:=n) (M:=M))
    (zero first : Fin 3 → Fin 3 → MomentCoefficients q (baseMap:=baseMap) D) : EnergyLower q D :=
  by
    let total (c : Fin 3 → Fin 3 → MomentCoefficients q (baseMap:=baseMap) D) (t : ℝ) :
        Lp ℝ 2 (μ q) →L[ℝ] Lp ℝ 2 (μ q) := ∑ i, ∑ j, (c i j).op q hp t
    have co (c : Fin 3 → Fin 3 → MomentCoefficients q (baseMap:=baseMap) D) : ContinuousOn (total c) D.regular :=
      continuousOn_finsetSum Finset.univ fun i _ => continuousOn_finsetSum Finset.univ fun j _ => (c i j).op_continuous q hp
    exact EnergyLower.ofContinuous q (fun t => weakFibreTerm q Y (total zero t) (total first t))
      ((weakFibreTerm_continuous q Y).comp_continuousOn (f:=fun t => (total zero t,total first t)) ((co zero).prodMk (co first)))

end Ricci5.Parabolic
