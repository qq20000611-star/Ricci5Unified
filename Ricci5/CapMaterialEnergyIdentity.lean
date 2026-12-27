import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletSeparability
import Ricci5.ParabolicMassEvolution
import DifferentialGeometry.Analysis.Parabolic.Dirichlet.FixedMassTrace

/-! Every terminal-test solution for the fixed reference mass has a continuous
physical L² representative, the prescribed initial trace, and an exact energy
balance between any two times of the slab. -/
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

theorem material_energy_identity (ht : 0<T) (A : ℝ → H1ComplDirichlet g →L[ℝ] H1ComplDirichlet g)
    (am : ∀ x, AEStronglyMeasurable (fun t => A t x) (timeMeasure T)) {C : ℝ}
    (ab : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤C) (u f : timeL2 (H1ComplDirichlet g) T) (u₀ : Mass g)
    (weak : ∀ φ : terminalTests (H1ComplDirichlet g) T,
      (∫ t, ⟪u t,A t (φ.val t)⟫_ℝ ∂timeMeasure T) -
      (∫ t, ⟪H1ComplDirichletToLp g (u t),H1ComplDirichletToLp g (deriv φ.val t)⟫_ℝ ∂timeMeasure T) =
      (∫ t, ⟪f t,φ.val t⟫_ℝ ∂timeMeasure T)+⟪u₀,H1ComplDirichletToLp g (φ.val 0)⟫_ℝ) :
    ∃ U : ℝ → Mass g, ContinuousOn U (Icc (0:ℝ) T) ∧ U 0=u₀ ∧
      U =ᵐ[timeMeasure T] (fun t => H1ComplDirichletToLp g (u t)) ∧ ∀ a b,
        a∈Icc (0:ℝ) T → b∈Icc (0:ℝ) T →
        ‖U b‖^2-‖U a‖^2=∫ t in a..b, 2*(⟪f t,u t⟫_ℝ-⟪u t,A t (u t)⟫_ℝ) := by
  let J := H1ComplDirichletToLp g
  obtain ⟨w,mass,dyn,initial⟩ := weak_mass_evolution ht J A am ab u f u₀ weak
  have adj (v : Mass g) : resolventDirichlet g v=J.adjoint v := by
    apply ext_inner_right ℝ
    intro x
    rw [resolventDirichlet_inner_eq_lpFunctional,J.adjoint_inner_left,real_inner_comm]
  have r := mass
  simp_rw [←adj] at r
  obtain ⟨U,con,aeU,energy⟩ := exists_continuous_l2_representative_of_resolvent_timeH1 g u w r
  have all : EqOn (fun t => resolventDirichlet g (U t)) w.toFun (Icc (0:ℝ) T) := by
    apply Measure.eqOn_Icc_of_ae_eq (μ:=volume) ht.ne _ ((resolventDirichlet g).continuous.comp_continuousOn con) w.continuousOn_toFun
    filter_upwards [aeU,r] with t hv he
    rw [Function.comp_apply,hv]; exact he
  refine ⟨U,con,?_,aeU,fun a b ha hb => ?_⟩
  · apply resolventDirichlet_injective g
    have tr : resolventDirichlet g (U 0) = w.toFun 0 := all (show (0:ℝ)∈Icc (0:ℝ) T from ⟨le_rfl,ht.le⟩)
    rw [tr,timeH1.toFun_zero,initial,adj]
  · rw [energy a b ha hb]
    apply intervalIntegral.integral_congr_ae_restrict
    have sub : uIoc a b⊆Icc (0:ℝ) T := uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
    filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) dyn] with t d
    rw [d,inner_sub_right,real_inner_comm (u t) (f t),ContinuousLinearMap.adjoint_inner_right,real_inner_comm (u t) (A t (u t))]

end Ricci5.Parabolic
