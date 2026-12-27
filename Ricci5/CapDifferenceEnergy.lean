import Ricci5.ParabolicDifferenceMass

/-! The square of the reference L² norm of the difference of two weak
solutions has an absolutely continuous representative and an exact
balance law on all subintervals, component by component. -/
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

theorem component_difference_balance (ht : 0<T)
    (A : ℝ → EnergyProduct ι (H1ComplDirichlet g) →L[ℝ] EnergyProduct ι (H1ComplDirichlet g))
    (am : ∀ x, AEStronglyMeasurable (fun t => A t x) (timeMeasure T)) {C : ℝ}
    (ab : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤C)
    {u v f : timeL2 (EnergyProduct ι (H1ComplDirichlet g)) T} {u₀ : EnergyProduct ι (Mass g)}
    (hu : BlockWeak (H1ComplDirichletToLp g) A f u₀ u) (hv : BlockWeak (H1ComplDirichletToLp g) A f u₀ v)
    (i : ι) :
    let d := fun t => u t-v t
    let F := fun t => 2*⟪d t i,-((A t).adjoint (d t)) i⟫_ℝ
    ∃ E : ℝ → ℝ, ContinuousOn E (Icc 0 T) ∧ (∀ t, 0≤E t) ∧ E 0=0 ∧
      E =ᵐ[timeMeasure T] (fun t => ‖H1ComplDirichletToLp g (d t i)‖^2) ∧
      Integrable F (timeMeasure T) ∧ ∀ a b, a∈Icc (0:ℝ) T → b∈Icc (0:ℝ) T →
        E b-E a=∫ t in a..b, F t := by
  intro d F
  let J := H1ComplDirichletToLp g
  obtain ⟨r,w,ve,mass,dyn,initial⟩ := difference_mass ht J A am ab hu hv i
  have adj (v : Mass g) : resolventDirichlet g v=J.adjoint v := by
    apply ext_inner_right ℝ
    intro x
    rw [resolventDirichlet_inner_eq_lpFunctional,J.adjoint_inner_left,real_inner_comm]
  have me := mass
  simp_rw [←adj] at me
  obtain ⟨U,con,aeU,energy⟩ := exists_continuous_l2_representative_of_resolvent_timeH1 g r w me
  have all : EqOn (fun t => resolventDirichlet g (U t)) w.toFun (Icc (0:ℝ) T) := by
    apply Measure.eqOn_Icc_of_ae_eq (μ:=volume) ht.ne _ ((resolventDirichlet g).continuous.comp_continuousOn con) w.continuousOn_toFun
    filter_upwards [aeU,me] with t hv he
    rw [Function.comp_apply,hv]; exact he
  have zero : U 0=0 := by
    apply resolventDirichlet_injective g
    have tr : resolventDirichlet g (U 0) = w.toFun 0 := all (show (0:ℝ)∈Icc (0:ℝ) T from ⟨le_rfl,ht.le⟩)
    rw [tr,timeH1.toFun_zero,initial,map_zero]
  have right : (fun t => 2*⟪r t,w.deriv t⟫_ℝ) =ᵐ[timeMeasure T] F := by
    filter_upwards [ve,dyn] with t er ed
    rw [er,ed]
  refine ⟨fun t => ‖U t‖^2,con.norm.pow 2,fun t => sq_nonneg _,by simp [zero],?_,
    (time_inner_integrable r w.deriv).congr right,?_⟩
  · filter_upwards [aeU,ve] with t e er
    rw [e,er]
  · intro a b ha hb
    rw [energy a b ha hb]
    have sub : uIoc a b⊆Icc (0:ℝ) T := uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
    exact intervalIntegral.integral_congr_ae_restrict
      (right.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)))

end Ricci5.Parabolic
