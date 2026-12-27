import Ricci5.KummerCoupledEnergy
import DifferentialGeometry.Analysis.Parabolic.Dirichlet.DriftSubPotentialFamily

/-! Finite coupled Dirichlet systems for the cometric of a smooth evolving
metric on an actual compact manifold with boundary. The drift fields and
potentials are allowed to be a full matrix. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology BigOperators
namespace Ricci5.Parabolic
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev DifferentialGeometry.Analysis.Sobolev.Hs
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {D : RealTimeInterval} (q : SmoothRiemannianMetric (𝓡∂ n) M)

structure DriftPotentialData (D : RealTimeInterval) where
  drift : ℝ → Cₛ^∞⟮𝓡∂ n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡∂ n) : M → Type _)⟯
  potential : ℝ → C^∞⟮𝓡∂ n, M; ℝ⟯
  driftContinuous : ContinuousOn (fun p : ℝ × M =>
    (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (drift p.1 p.2) : TangentBundle (𝓡∂ n) M))
    (D.regular ×ˢ (univ : Set M))
  divergenceContinuous : ContinuousOn (fun p : ℝ × M => divergence (I:=𝓡∂ n)
    (leviCivitaConnectionOfMetric (I:=𝓡∂ n) q) (drift p.1) p.2) (D.regular ×ˢ (univ : Set M))
  potentialContinuous : ContinuousOn (fun p : ℝ × M => potential p.1 p.2) (D.regular ×ˢ (univ : Set M))

/-- Evaluation of the principal cometric difference against a smooth
Dirichlet test, in the reference volume of the initial metric. -/
def cometricTest (g : SmoothRiemannianMetric (𝓡∂ n) M) (v : DirichletHs q 1)
    (φ : SmoothScalarDirichlet q) : ℝ :=
  ∫ x, dirichletHsZeroEquivL2 q (dirichletHsInclusion (show (0:ℝ)≤1 by norm_num) v) x *
    divergence (I:=𝓡∂ n) (leviCivitaConnectionOfMetric (I:=𝓡∂ n) q)
      (WithBoundary.gradGWithBoundarySection (I:=𝓡∂ n) g φ.smooth φ.interior_support -
       WithBoundary.gradGWithBoundarySection (I:=𝓡∂ n) q φ.smooth φ.interior_support) x
    ∂riemannianVolumeMeasure (I:=𝓡∂ n) (M:=M) q

variable {ι : Type*} [Fintype ι]
/-- Local Dirichlet evolution with prescribed forcing, continuous initial traces and
weak equality for every smooth test in the reference metric's volume. -/
def DirichletEvolutionOn (D : RealTimeInterval) (gtime : ℝ → SmoothRiemannianMetric (𝓡∂ n) M)
    (B : ι → ι → DriftPotentialData (gtime 0) D) : Prop :=
    let g := gtime 0
    ∃ T : ℝ, 0<T ∧ Icc (0:ℝ) T⊆D.regular ∧
      ∀ (u₀ : ι → DirichletHs g 0) (f : ι → timeL2 (DirichletHs g (-1)) T),
        ∃ (u : ι → timeH1 (DirichletHs g (-1)) T) (H : ι → timeL2 (DirichletHs g 1) T)
          (V : ι → ℝ → DirichletHs g 0), ∀ i,
          ContinuousOn (V i) (Icc 0 T) ∧ V i 0=u₀ i ∧
          (fun t => dirichletHsInclusion (show (0:ℝ)≤1 by norm_num) (H i t)) =ᵐ[timeMeasure T] V i ∧
          (∀ t∈Icc 0 T, dirichletHsInclusion (show (-1:ℝ)≤0 by norm_num) (V i t)=(u i).toFun t) ∧
          ∀ᵐ t ∂timeMeasure T, ∀ φ : SmoothScalarDirichlet g,
            dirichletHsNegOneEquivH1Dual g ((u i).deriv t) (smoothToH1ComplDirichlet g φ) =
              dirichletHsNegOneEquivH1Dual g
                (dirichletBilinearFormToHs g (-dirichletEnergyForm g) (H i t)) (smoothToH1ComplDirichlet g φ) +
              cometricTest g (gtime t) (H i t) φ +
              dirichletHsNegOneEquivH1Dual g
                (∑ j, dirichletDriftSubPotential g ((B i j).drift t) ((B i j).potential t) (V j t))
                (smoothToH1ComplDirichlet g φ) +
              dirichletHsNegOneEquivH1Dual g (f i t) (smoothToH1ComplDirichlet g φ)

theorem coupled_evolving_cometric
    {G : MetricConnectionFamilyOn (I:=𝓡∂ n) (M:=M) D}
    (smoothG : MetricFamilySmoothOn (I:=𝓡∂ n) (M:=M) D G.metric)
    (atZero : (0:ℝ)∈D.regular) (B : ι → ι → DriftPotentialData (G.metric 0) D) :
    DirichletEvolutionOn D G.metric B := by
  unfold DirichletEvolutionOn
  intro g
  obtain ⟨T₀,P,ht,hreg,pm,pb,symbol⟩ := exists_dirichletCometricDifferenceLaplacianOnIcc smoothG g rfl atZero
    (eta:=1/2) (by norm_num)
  let op (i j : ι) := dirichletDriftSubPotentialOnIcc g (B i j).drift (B i j).potential T₀
  have sub : (Icc (0:ℝ) T₀ ×ˢ (univ : Set M))⊆D.regular ×ˢ (univ : Set M) :=
    Set.prod_mono hreg Subset.rfl
  have meas i j v : AEStronglyMeasurable (fun t => op i j t v) (timeMeasure T₀) :=
    dirichletDriftSubPotentialOnIcc_apply_aestronglyMeasurable g _ _
      ((B i j).driftContinuous.mono sub) ((B i j).potentialContinuous.mono sub) v
  have bounded i j : ∃ C : ℝ≥0, ∀ t, ‖op i j t‖≤(C:ℝ) := by
    obtain ⟨c,hc,h⟩ := exists_uniform_norm_dirichletDriftSubPotentialOnIcc g _ _
      ((B i j).driftContinuous.mono sub) ((B i j).divergenceContinuous.mono sub) ((B i j).potentialContinuous.mono sub)
    exact ⟨⟨c,hc⟩,h⟩
  choose C bound using bounded
  obtain ⟨T,hT,leT,sol⟩ := coupled_energy_solution g ht P pm ⟨1/2,by norm_num⟩ pb
    (by change (1/2:ℝ)<1; norm_num) op meas C bound
  have in₀ : Icc (0:ℝ) T⊆Icc 0 T₀ := Icc_subset_Icc le_rfl leT
  refine ⟨T,hT,in₀.trans hreg,fun u₀ f => ?_⟩
  obtain ⟨u,H,L,eqn⟩ := sol u₀ f
  have trace i := exists_continuous_dirichletHs_zero_representative g hT (u i) (H i) (eqn i).2.1
  choose V vc ve vp energy using trace
  have eqVL (i : ι) : V i =ᵐ[timeMeasure T] L i := by
    filter_upwards [ve i,(eqn i).2.1,(eqn i).2.2.1] with t ev eh el
    apply DirichletHs.dirichletHsInclusion_injective (show (-1:ℝ)≤0 by norm_num)
    rw [ev,←DirichletHs.dirichletHsInclusion_trans_apply]
    exact eh.trans el.symm
  refine ⟨u,H,V,fun i => ⟨vc i,?_,(ve i).symm,vp i,?_⟩⟩
  · apply DirichletHs.dirichletHsInclusion_injective (show (-1:ℝ)≤0 by norm_num)
    rw [vp i 0 ⟨le_rfl,hT.le⟩,timeH1.toFun_zero,(eqn i).1]
  · filter_upwards [(eqn i).2.2.2,ae_all_iff.mpr eqVL,ae_restrict_mem measurableSet_Icc] with t ht ev htmem
    have mem := in₀ htmem
    intro φ
    have replace : (∑ j, op i j t (L j t)) =
        ∑ j, dirichletDriftSubPotential g ((B i j).drift t) ((B i j).potential t) (V j t) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [ev j]
      exact congrArg (fun F => F (L j t)) (dirichletDriftSubPotentialOnIcc_eq g _ _ mem)
    rw [ht,replace]
    simp only [map_add,add_apply]
    rw [symbol t mem (H i t) φ]
    rfl

end Ricci5.Parabolic
