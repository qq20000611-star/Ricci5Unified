import Ricci5.CapComponentEvolution

/-! The projected evolution has a strong trace in each component of the
physical reference L² space. No diagonalization of the couplings is used. -/
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal
namespace Ricci5.Parabolic
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic.Dirichlet DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet DifferentialGeometry.Integral.Measure
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric (𝓡∂ n) M) {T : ℝ}
private abbrev Mass := Lp ℝ 2 (riemannianVolumeMeasure (I:=𝓡∂ n) (M:=M) g)

variable {ι : Type*} [Fintype ι]

theorem component_energy_identity (ht : 0<T)
    (A : ℝ → EnergyProduct ι (H1ComplDirichlet g) →L[ℝ] EnergyProduct ι (H1ComplDirichlet g))
    (am : ∀ x, AEStronglyMeasurable (fun t => A t x) (timeMeasure T)) {C : ℝ}
    (ab : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤C) (u f : timeL2 (EnergyProduct ι (H1ComplDirichlet g)) T)
    (u₀ : EnergyProduct ι (Mass g))
    (weak : ∀ φ : terminalTests (EnergyProduct ι (H1ComplDirichlet g)) T,
      (∫ t, ⟪u t,A t (φ.val t)⟫_ℝ ∂timeMeasure T) -
      (∫ t, ⟪blockDiag ι (H1ComplDirichletToLp g) (u t),blockDiag ι (H1ComplDirichletToLp g) (deriv φ.val t)⟫_ℝ ∂timeMeasure T) =
      (∫ t, ⟪f t,φ.val t⟫_ℝ ∂timeMeasure T)+⟪u₀,blockDiag ι (H1ComplDirichletToLp g) (φ.val 0)⟫_ℝ)
    (i : ι) :
    ∃ U : ℝ → Mass g, ContinuousOn U (Icc (0:ℝ) T) ∧ U 0=u₀ i ∧
      U =ᵐ[timeMeasure T] (fun t => H1ComplDirichletToLp g (u t i)) ∧ ∀ a b,
        a∈Icc (0:ℝ) T → b∈Icc (0:ℝ) T →
        ‖U b‖^2-‖U a‖^2=∫ t in a..b, 2*⟪u t i,f t i-((A t).adjoint (u t)) i⟫_ℝ := by
  let J := H1ComplDirichletToLp g
  obtain ⟨v,w,ve,mass,dyn,initial⟩ := component_mass_evolution ht J A am ab u f u₀ weak i
  have adj (v : Mass g) : resolventDirichlet g v=J.adjoint v := by
    apply ext_inner_right ℝ
    intro x
    rw [resolventDirichlet_inner_eq_lpFunctional,J.adjoint_inner_left,real_inner_comm]
  have r := mass
  simp_rw [←adj] at r
  obtain ⟨U,con,aeU,energy⟩ := exists_continuous_l2_representative_of_resolvent_timeH1 g v w r
  have all : EqOn (fun t => resolventDirichlet g (U t)) w.toFun (Icc (0:ℝ) T) := by
    apply Measure.eqOn_Icc_of_ae_eq (μ:=volume) ht.ne _ ((resolventDirichlet g).continuous.comp_continuousOn con) w.continuousOn_toFun
    filter_upwards [aeU,r] with t hv he
    rw [Function.comp_apply,hv]; exact he
  refine ⟨U,con,?_,aeU.trans (ve.mono fun t h => congrArg J h),fun a b ha hb => ?_⟩
  · apply resolventDirichlet_injective g
    have tr : resolventDirichlet g (U 0) = w.toFun 0 := all (show (0:ℝ)∈Icc (0:ℝ) T from ⟨le_rfl,ht.le⟩)
    rw [tr,timeH1.toFun_zero,initial,adj]
  · rw [energy a b ha hb]
    apply intervalIntegral.integral_congr_ae_restrict
    have sub : uIoc a b⊆Icc (0:ℝ) T := uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
    filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) dyn,
      ae_mono (Measure.restrict_mono sub le_rfl) ve] with t d e
    rw [d,e]

end Ricci5.Parabolic
