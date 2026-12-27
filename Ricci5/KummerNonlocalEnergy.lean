import Ricci5.KummerCometricSystem

/-! Order-one terms may depend on the whole transverse fibre. A norm-bounded
operator L² → H⁻¹ is sufficient on each regular time slab; no pointwise
locality assumption on the feedback enters the evolution theorem. -/
set_option backward.isDefEq.respectTransparency false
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

structure EnergyLower (D : RealTimeInterval) where
  operator : ℝ → DirichletHs q 0 →L[ℝ] DirichletHs q (-1)
  onSlab : ∀ {S : ℝ}, 0<S → Icc (0:ℝ) S⊆D.regular →
    ∃ (Q : ℝ → DirichletHs q 0 →L[ℝ] DirichletHs q (-1)) (C : ℝ≥0),
      (∀ v, AEStronglyMeasurable (fun t => Q t v) (timeMeasure S)) ∧
      (∀ t, ‖Q t‖≤(C:ℝ)) ∧ ∀ t∈Icc (0:ℝ) S, Q t=operator t

def EnergyLower.ofContinuous (A : ℝ → DirichletHs q 0 →L[ℝ] DirichletHs q (-1))
    (hA : ContinuousOn A D.regular) : EnergyLower q D where
  operator := A
  onSlab {S} hS sub := by
    let τ (t : ℝ) := max 0 (min t S)
    have range (t : ℝ) : τ t∈Icc (0:ℝ) S :=
      ⟨le_max_left _ _,max_le hS.le (min_le_right _ _)⟩
    have cτ : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
    have ca : Continuous (A ∘ τ) := (hA.mono sub).comp_continuous cτ range
    have cn : Continuous (fun F : DirichletHs q 0 →L[ℝ] DirichletHs q (-1) => ‖F‖) :=
      continuous_norm (E := (DirichletHs q 0 →L[ℝ] DirichletHs q (-1)))
    have cnA := cn.comp_continuousOn (hA.mono sub)
    obtain ⟨C,bd⟩ := isCompact_Icc.bddAbove_image cnA
    refine ⟨A ∘ τ,Real.toNNReal C,fun v => (ca.clm_apply continuous_const).aestronglyMeasurable,fun t => ?_,fun t ht => ?_⟩
    · exact (bd ⟨τ t,range t,rfl⟩).trans (Real.le_coe_toNNReal C)
    · simp [τ,min_eq_left ht.2,max_eq_right ht.1]

def EnergyLower.ofDrift (B : DriftPotentialData q D) : EnergyLower q D where
  operator t := dirichletDriftSubPotential q (B.drift t) (B.potential t)
  onSlab hS hreg := by
    have sub := Set.prod_mono hreg (Subset.rfl : (univ : Set M)⊆univ)
    obtain ⟨c,hc,bound⟩ := exists_uniform_norm_dirichletDriftSubPotentialOnIcc q _ _
      (B.driftContinuous.mono sub) (B.divergenceContinuous.mono sub) (B.potentialContinuous.mono sub)
    exact ⟨_,⟨c,hc⟩,dirichletDriftSubPotentialOnIcc_apply_aestronglyMeasurable q _ _
      (B.driftContinuous.mono sub) (B.potentialContinuous.mono sub),bound,
      fun _ ht => dirichletDriftSubPotentialOnIcc_eq q _ _ ht⟩

def EnergyLower.add (a b : EnergyLower q D) : EnergyLower q D where
  operator t := a.operator t+b.operator t
  onSlab hS sub := by
    obtain ⟨U,C,um,ub,ue⟩ := a.onSlab hS sub
    obtain ⟨V,K,vm,vb,ve⟩ := b.onSlab hS sub
    exact ⟨fun t => U t+V t,C+K,fun v => (um v).add (vm v),fun t => (show ‖U t+V t‖≤(C:ℝ)+(K:ℝ) from (norm_add_le (U t) (V t)).trans (add_le_add (ub t) (vb t))),
      fun t ht => congrArg₂ (·+·) (ue t ht) (ve t ht)⟩

variable {ι : Type*} [Fintype ι]
/-- Local Dirichlet evolution with prescribed forcing, continuous initial traces and
weak equality for every smooth test in the reference metric's volume. -/
def DirichletOperatorEvolution (D : RealTimeInterval) (gtime : ℝ → SmoothRiemannianMetric (𝓡∂ n) M)
    (A : ι → ι → ℝ → DirichletHs (gtime 0) 0 →L[ℝ] DirichletHs (gtime 0) (-1)) : Prop :=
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
                (∑ j, A i j t (V j t))
                (smoothToH1ComplDirichlet g φ) +
              dirichletHsNegOneEquivH1Dual g (f i t) (smoothToH1ComplDirichlet g φ)

theorem coupled_cometric_with_nonlocal
    {G : MetricConnectionFamilyOn (I:=𝓡∂ n) (M:=M) D}
    (smoothG : MetricFamilySmoothOn (I:=𝓡∂ n) (M:=M) D G.metric)
    (atZero : (0:ℝ)∈D.regular) (A : ι → ι → EnergyLower (G.metric 0) D) :
    DirichletOperatorEvolution D G.metric (fun i j => (A i j).operator) := by
  unfold DirichletOperatorEvolution
  intro g
  obtain ⟨T₀,P,ht,hreg,pm,pb,symbol⟩ := exists_dirichletCometricDifferenceLaplacianOnIcc smoothG g rfl atZero
    (eta:=1/2) (by norm_num)
  choose op C meas bound same using fun i j => (A i j).onSlab ht hreg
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
        ∑ j, (A i j).operator t (V j t) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [ev j]
      exact congrArg (fun F => F (L j t)) (same i j t mem)
    rw [ht,replace]
    simp only [map_add,add_apply]
    rw [symbol t mem (H i t) φ]
    rfl


end Ricci5.Parabolic
