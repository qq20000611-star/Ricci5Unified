import Ricci5.CoupledDirichletTime
import Ricci5.KummerTensorDirichletSystem

/-! A common positive interval and the almost-everywhere evolution law
for the finite system, with arbitrary initial values and forcing. -/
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
variable {g : SmoothRiemannianMetric (𝓡∂ n) M} {a T T₀ : ℝ}

def DirichletBlock.restrict (A : DirichletBlock g a T₀) (h : T≤T₀) : DirichletBlock g a T := by
  have sub : timeMeasure T≤timeMeasure T₀ := Measure.restrict_mono (Icc_subset_Icc le_rfl h) le_rfl
  exact ⟨A.high,fun v => (A.highMeas v).mono_measure sub,A.highNorm,ae_mono sub A.highBound,
    A.low,fun v => (A.lowMeas v).mono_measure sub,A.lowNorm,ae_mono sub A.lowBound⟩

theorem DirichletBlock.apply_ae (A : DirichletBlock g a T)
    (U₂ : timeL2 (DirichletHs g (a+2)) T) (U₁ : timeL2 (DirichletHs g (a+1)) T) :
    ⇑(A.apply U₂ U₁) =ᵐ[timeMeasure T] fun t => A.high t (U₂ t)+A.low t (U₁ t) := by
  let H := Lp.multiplicationOperator (p:=2) A.high A.highMeas A.highNorm A.highBound U₂
  let L := Lp.multiplicationOperator (p:=2) A.low A.lowMeas A.lowNorm A.lowBound U₁
  filter_upwards [Lp.coeFn_add H L,
    Lp.multiplicationOperator_apply_ae A.high A.highMeas A.highNorm A.highBound U₂,
    Lp.multiplicationOperator_apply_ae A.low A.lowMeas A.lowNorm A.lowBound U₁] with t e eH eL
  exact e.trans (congrArg₂ (·+·) eH eL)

theorem exists_local_coupled_heat {ι : Type*} [Fintype ι] (h₀ : 0<T₀)
    (A : ι → ι → DirichletBlock g a T₀) (K : ℝ≥0) (hk : K<1)
    (rows : ∀ i, (∑ j, ((A i j).highNorm:ℝ))≤K) :
    ∃ T : ℝ, 0<T ∧ T≤T₀ ∧ ∀ (u₀ : ι → DirichletHs g (a+1)) (f : ι → timeL2 (DirichletHs g a) T),
      ∃ (u : ι → timeH1 (DirichletHs g a) T) (H : ι → timeL2 (DirichletHs g (a+2)) T)
        (L : ι → timeL2 (DirichletHs g (a+1)) T), ∀ i,
        (u i).initial=dirichletHsInclusion (show a≤a+1 by linarith) (u₀ i) ∧
        (fun t => dirichletHsInclusion (show a≤a+2 by linarith) (H i t)) =ᵐ[timeMeasure T] (u i).toFun ∧
        (fun t => dirichletHsInclusion (show a≤a+1 by linarith) (L i t)) =ᵐ[timeMeasure T] (u i).toFun ∧
        (u i).deriv =ᵐ[timeMeasure T] fun t => dirichletHsLaplacian g a (H i t) +
          ((∑ j, ((A i j).high t (H j t)+(A i j).low t (L j t)))+f i t) := by
  obtain ⟨T,hT,hTT,hT1,q,hq,allrows⟩ := exists_short_row_bounds h₀
    (fun i j => (A i j).highNorm) (fun i j => (A i j).lowNorm) K hk rows
  refine ⟨T,hT,hTT,fun u₀ f => ?_⟩
  let B (i j : ι) := (A i j).restrict hTT
  obtain ⟨u,H,L,hu⟩ := coupled_dirichlet_solution hT hT1 B q hq allrows u₀ f
  refine ⟨u,H,L,fun i => ?_⟩
  obtain ⟨initial,high,low,eq⟩ := hu i
  refine ⟨initial,high,low,?_⟩
  let D := timeDirichletHsLaplacian g a (H i)
  let V (j : ι) := (B i j).apply (H j) (L j)
  change (u i).deriv=D+((∑ j, V j)+f i) at eq
  have group : ∀ᵐ t ∂timeMeasure T, ∀ j, V j t=(A i j).high t (H j t)+(A i j).low t (L j t) :=
    ae_all_iff.mpr (fun j => (B i j).apply_ae (H j) (L j))
  filter_upwards [Lp.coeFn_add D ((∑ j, V j)+f i), Lp.coeFn_add (∑ j, V j) (f i),
    Lp.coeFn_fun_finsetSum Finset.univ V, timeDirichletHsLaplacian_coeFn (H i), group]
    with t whole right sum laplace terms
  rw [eq,whole,Pi.add_apply,right,Pi.add_apply,sum,laplace]
  simp only [terms]

end Ricci5.Parabolic
