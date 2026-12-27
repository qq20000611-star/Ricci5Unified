import DifferentialGeometry.Analysis.Parabolic.Dirichlet.CometricDifferenceFamily
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletFormBounds
import Mathlib.Algebra.QuadraticDiscriminant

/-! The principal Dirichlet energy for an arbitrary uniformly equivalent metric,
integrated against the material reference volume. The ellipticity bound is
for the actual time-slice cometric, with no small perturbation assumption. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace ENNReal
namespace Ricci5.Parabolic
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.Dirichlet DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian DifferentialGeometry.Analysis.Sobolev.Hs
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩

def fixedVolumeForm (q h : SmoothRiemannianMetric (𝓡∂ n) M) :
    SmoothScalarDirichlet q →ₗ[ℝ] SmoothScalarDirichlet q →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => dirichletEnergy q u v+dirichletCometricDifferenceForm q h u v)
    (fun u v w => by rw [dirichletEnergy_add_left,dirichletCometricDifferenceForm_add_left]; ring)
    (fun c u v => by rw [dirichletEnergy_smul_left,dirichletCometricDifferenceForm_smul_left,smul_eq_mul]; ring)
    (fun u v w => by rw [dirichletEnergy_add_right,dirichletCometricDifferenceForm_add_right]; ring)
    (fun c u v => by rw [dirichletEnergy_smul_right,dirichletCometricDifferenceForm_smul_right,smul_eq_mul]; ring)

private def gradDensity {q : SmoothRiemannianMetric (𝓡∂ n) M} (h : SmoothRiemannianMetric (𝓡∂ n) M)
    (u v : SmoothScalarDirichlet q) (x : M) :=
  h.inner x (gradFun (I:=𝓡∂ n) h u.toFun x) (gradFun (I:=𝓡∂ n) h v.toFun x)

private theorem density_int (q h : SmoothRiemannianMetric (𝓡∂ n) M) (u v : SmoothScalarDirichlet q) :
    Integrable (gradDensity h u v) (riemannianVolumeMeasure (I:=𝓡∂ n) (M:=M) q) := by
  letI := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I:=𝓡∂ n) (M:=M) q
  exact (DifferentialGeometry.Geometry.Operator.WithBoundary.continuous_g_inner_gradFun_gradFun
    h u.smooth v.smooth).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem fixedVolumeForm_integral (q h : SmoothRiemannianMetric (𝓡∂ n) M) (u v : SmoothScalarDirichlet q) :
    fixedVolumeForm q h u v=∫ x, h.inner x (gradFun (I:=𝓡∂ n) h u.toFun x)
      (gradFun (I:=𝓡∂ n) h v.toFun x) ∂riemannianVolumeMeasure (I:=𝓡∂ n) (M:=M) q := by
  have grad (x : M) : metricComparisonEndomorphism (I:=𝓡∂ n) q h x (gradFun (I:=𝓡∂ n) q u.toFun x)=
      gradFun (I:=𝓡∂ n) h u.toFun x := by
    apply gradFun_unique h u.toFun
    intro w
    rw [metricComparisonEndomorphism_apply,inverseMetricSharpFib_inner,cotangentToDualLinear_apply,cotangentToDual_g0FlatCLM]
    exact gradFun_metricDual q u.toFun x w
  have diff : dirichletCometricDifferenceForm q h u v=
      ∫ x, gradDensity h u v x-gradDensity q u v x ∂riemannianVolumeMeasure (I:=𝓡∂ n) (M:=M) q := by
    apply integral_congr_ae
    filter_upwards with x
    have same : h.inner x (gradFun (I:=𝓡∂ n) h u.toFun x) (gradFun (I:=𝓡∂ n) h v.toFun x)=
        q.inner x (gradFun (I:=𝓡∂ n) h u.toFun x) (gradFun (I:=𝓡∂ n) q v.toFun x) := by
      rw [h.symm x,q.symm x,gradFun_metricDual,gradFun_metricDual]
    dsimp only [gradDensity]
    rw [same,←grad,metricComparisonEndomorphism_eq_diff_add_id,map_add,add_apply]
    simp
  change dirichletEnergy q u v+dirichletCometricDifferenceForm q h u v=_
  rw [diff,integral_sub (density_int q h u v) (density_int q q u v)]
  change dirichletEnergy q u v+((∫ x, gradDensity h u v x ∂_)-dirichletEnergy q u v)=_
  rw [add_sub_cancel] <;> rfl

theorem fixedVolumeForm_comparison (q h : SmoothRiemannianMetric (𝓡∂ n) M) {C : ℝ} (hc : 1≤C)
    (eqv : ∀ x : M, ∀ v : TangentSpace (𝓡∂ n) x, C⁻¹*q.inner x v v≤h.inner x v v ∧ h.inner x v v≤C*q.inner x v v)
    (u : SmoothScalarDirichlet q) :
    C⁻¹*dirichletEnergy q u u≤fixedVolumeForm q h u u ∧ fixedVolumeForm q h u u≤C*dirichletEnergy q u u := by
  have iden (k : SmoothRiemannianMetric (𝓡∂ n) M) (x : M) :
      gradDensity k u u x=normSq0S (I:=𝓡∂ n) k x 1 (differential1FormFun (I:=𝓡∂ n) u.toFun x) := by
    rw [normSq0S_eq_inner]
    exact (inner0S_differential1FormFun_pair_eq_grad_inner (I:=𝓡∂ n) k u.toFun u.toFun x).symm
  have comp (x : M) : C⁻¹*gradDensity q u u x≤gradDensity h u u x ∧ gradDensity h u u x≤C*gradDensity q u u x := by
    rw [iden,iden]
    have order := normSq0S_upper_le_of_equiv (I:=𝓡∂ n) q h x 1 hc (eqv x) (differential1FormFun (I:=𝓡∂ n) u.toFun x)
    have rev := normSq0S_upper_le_of_equiv (I:=𝓡∂ n) h q x 1 hc (metric_equiv_symm q h x hc (eqv x))
      (differential1FormFun (I:=𝓡∂ n) u.toFun x)
    rw [pow_one] at order rev
    exact ⟨(inv_mul_le_iff₀ (by linarith : 0<C)).2 rev,order⟩
  rw [fixedVolumeForm_integral]
  change C⁻¹*(∫ x, gradDensity q u u x ∂_)≤(∫ x, gradDensity h u u x ∂_) ∧
    (∫ x, gradDensity h u u x ∂_)≤C*(∫ x, gradDensity q u u x ∂_)
  rw [←integral_const_mul,←integral_const_mul]
  exact ⟨integral_mono ((density_int q q u u).const_mul _) (density_int q h u u) (fun x => (comp x).1),
    integral_mono (density_int q h u u) ((density_int q q u u).const_mul _) (fun x => (comp x).2)⟩

theorem fixedVolumeForm_bound (q h : SmoothRiemannianMetric (𝓡∂ n) M) {C : ℝ} (hc : 1≤C)
    (eqv : ∀ x : M, ∀ v : TangentSpace (𝓡∂ n) x, C⁻¹*q.inner x v v≤h.inner x v v ∧ h.inner x v v≤C*q.inner x v v)
    (u v : SmoothScalarDirichlet q) : |fixedVolumeForm q h u v|≤C*‖u‖*‖v‖ := by
  let B := fixedVolumeForm q h
  have hp (x : SmoothScalarDirichlet q) : 0≤B x x :=
    (mul_nonneg (inv_nonneg.mpr (by linarith)) (dirichletEnergy_self_nonneg q x)).trans
      (fixedVolumeForm_comparison q h hc eqv x).1
  have bound (x : SmoothScalarDirichlet q) : B x x≤C*‖x‖^2 := by
    have hx := abs_dirichletEnergy_le_norm q x x
    rw [abs_of_nonneg (dirichletEnergy_self_nonneg q x),←sq] at hx
    exact (fixedVolumeForm_comparison q h hc eqv x).2.trans (mul_le_mul_of_nonneg_left hx (by linarith))
  have sy : B v u=B u v := congrArg₂ (·+·) (dirichletEnergy_symm q v u) (dirichletCometricDifferenceForm_symm q h v u)
  have disc : discrim (B u u) (2*B u v) (B v v)≤0 := by
    apply discrim_le_zero
    intro t
    have H := hp (t • u+v)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,sy] at H
    nlinarith only [H]
  have bs : (B u v)^2≤B u u*B v v := by unfold discrim at disc; nlinarith only [disc]
  have bd := mul_le_mul (bound u) (bound v) (hp v) (mul_nonneg (by linarith) (sq_nonneg _))
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _))).mp
  rw [sq_abs]
  exact bs.trans (bd.trans_eq (by ring))

end Ricci5.Parabolic
