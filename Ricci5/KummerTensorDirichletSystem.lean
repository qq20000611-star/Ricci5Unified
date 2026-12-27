import Ricci5.CoupledDirichletRows
import DifferentialGeometry.Analysis.Parabolic.Dirichlet.MaximalRegularity.Nonautonomous

/-! Finite coupled systems on a compact manifold with boundary.
Each component is solved by the actual Dirichlet heat Duhamel operator.
The matrix of time-dependent perturbations may couple distinct components. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff NNReal BigOperators
namespace Ricci5.Parabolic
open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.Hs
open DifferentialGeometry.Analysis.Parabolic.Dirichlet.MaximalRegularity
open DifferentialGeometry.Integral.L2

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
variable (g : SmoothRiemannianMetric (𝓡∂ n) M)

structure DirichletBlock (a T : ℝ) where
  high : ℝ → DirichletHs g (a+2) →L[ℝ] DirichletHs g a
  highMeas : ∀ v, AEStronglyMeasurable (fun t => high t v) (timeMeasure T)
  highNorm : ℝ≥0
  highBound : ∀ᵐ t ∂timeMeasure T, ‖high t‖≤(highNorm:ℝ)
  low : ℝ → DirichletHs g (a+1) →L[ℝ] DirichletHs g a
  lowMeas : ∀ v, AEStronglyMeasurable (fun t => low t v) (timeMeasure T)
  lowNorm : ℝ≥0
  lowBound : ∀ᵐ t ∂timeMeasure T, ‖low t‖≤(lowNorm:ℝ)

variable {g}
def DirichletBlock.apply {a T : ℝ} (A : DirichletBlock g a T)
    (U₂ : timeL2 (DirichletHs g (a+2)) T) (U₁ : timeL2 (DirichletHs g (a+1)) T) :
    timeL2 (DirichletHs g a) T :=
  Lp.multiplicationOperator (p:=2) A.high A.highMeas A.highNorm A.highBound U₂+
  Lp.multiplicationOperator (p:=2) A.low A.lowMeas A.lowNorm A.lowBound U₁

theorem coupled_dirichlet_solution {ι : Type*} [Fintype ι] {a T : ℝ} (hT : 0<T) (hT1 : T≤1)
    (A : ι → ι → DirichletBlock g a T) (K : ℝ≥0) (hk : K<1)
    (rows : ∀ i, (∑ j : ι, (((A i j).highNorm:ℝ)*(1+T)+((A i j).lowNorm:ℝ)*(2*Real.sqrt T)))≤K)
    (u₀ : ι → DirichletHs g (a+1)) (f : ι → timeL2 (DirichletHs g a) T) :
    ∃ (U : ι → MaximalRegularitySolutionSpace (g:=g) a T)
      (U₂ : ι → timeL2 (DirichletHs g (a+2)) T) (U₁ : ι → timeL2 (DirichletHs g (a+1)) T), ∀ i,
      timeH1.trace0 _ T (U i)=dirichletHsInclusion (show a≤a+1 by linarith) (u₀ i) ∧
      (fun t => dirichletHsInclusion (show a≤a+2 by linarith) (U₂ i t)) =ᵐ[timeMeasure T] (U i).toFun ∧
      (fun t => dirichletHsInclusion (show a≤a+1 by linarith) (U₁ i t)) =ᵐ[timeMeasure T] (U i).toFun ∧
      timeH1.timeDeriv _ T (U i)=timeDirichletHsLaplacian g a (U₂ i)+
        ((∑ j, (A i j).apply (U₂ j) (U₁ j))+f i) := by
  let c (i j : ι) : ℝ≥0 := ⟨((A i j).highNorm:ℝ)*(1+T)+((A i j).lowNorm:ℝ)*(2*Real.sqrt T),by positivity⟩
  let B (i j : ι) := nonautonomousMap a hT (u₀ j)
    (A i j).high (A i j).highMeas (A i j).highNorm (A i j).highBound
    (A i j).low (A i j).lowMeas (A i j).lowNorm (A i j).lowBound
  have lip (i j : ι) (x y) : dist (B i j x) (B i j y) ≤ (c i j:ℝ)*dist x y :=
    nonautonomousMap_dist_le hT hT1 (u₀ j)
      (A i j).high (A i j).highMeas (A i j).highNorm (A i j).highBound
      (A i j).low (A i j).lowMeas (A i j).lowNorm (A i j).lowBound x y
  obtain ⟨rhs,he,_⟩ := coupled_forcing_unique B c K hk rows lip f
  exact ⟨fun i => maximalRegularityDuhamelMap a hT (u₀ i) (rhs i),
    fun i => maximalRegularityDuhamelSolField a hT (u₀ i) (rhs i),
    fun i => maximalRegularityDuhamelSolFieldHa1 a hT (u₀ i) (rhs i),fun i =>
    ⟨maximalRegularityDuhamelMap_trace0 hT (u₀ i) (rhs i),
     maximalRegularityDuhamelSolField_toFun_ae hT (u₀ i) (rhs i),
     maximalRegularityDuhamelSolFieldHa1_toFun_ae hT hT1 (u₀ i) (rhs i),
     (maximalRegularityDuhamelMap_timeDeriv_eq hT (u₀ i) (rhs i)).trans (congrArg (fun z => _+z) (he i))⟩⟩

end Ricci5.Parabolic
