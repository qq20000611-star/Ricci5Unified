import Ricci5.CapCometricEnergy
import Ricci5.ParabolicOrderOneSlab
import DifferentialGeometry.Geometry.Metric.Family.UniformEquivalence

/-! A time-dependent uniformly elliptic cometric in the fixed Hilbert
space of the material cap. On a prescribed compact regular slab the
metric family itself supplies the equivalence constants. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace ENNReal NNReal
namespace Ricci5.Parabolic
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.Dirichlet DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet DifferentialGeometry.Analysis.Sobolev.Hs
open DifferentialGeometry.Integral.Measure
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩

variable (q h : SmoothRiemannianMetric (𝓡∂ n) M) {C : ℝ} (hc : 1≤C)
abbrev CapEquiv (C : ℝ) := ∀ x : M, ∀ v : TangentSpace (𝓡∂ n) x,
    C⁻¹*q.inner x v v≤h.inner x v v ∧ h.inner x v v≤C*q.inner x v v
variable (eqv : CapEquiv q h C)

def fixedVolumeSmooth : SmoothScalarDirichlet q →L[ℝ] SmoothScalarDirichlet q →L[ℝ] ℝ :=
  (fixedVolumeForm q h).mkContinuous₂ C (fun u v => by
    rw [Real.norm_eq_abs]; exact fixedVolumeForm_bound q h hc eqv u v)

def capEnergy : H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q →L[ℝ] ℝ :=
  DifferentialGeometry.Analysis.bilinearFromCompletion (fixedVolumeSmooth q h hc eqv)

theorem capEnergy_smooth (u v : SmoothScalarDirichlet q) :
    capEnergy q h hc eqv (smoothToH1ComplDirichlet q u) (smoothToH1ComplDirichlet q v)=fixedVolumeForm q h u v := by
  change DifferentialGeometry.Analysis.bilinearFromCompletion (fixedVolumeSmooth q h hc eqv) (u : UniformSpace.Completion (SmoothScalarDirichlet q)) (v : UniformSpace.Completion (SmoothScalarDirichlet q))=_
  rw [DifferentialGeometry.Analysis.bilinearFromCompletion_apply_coe]
  rfl

private local instance : SeminormedAddCommGroup (H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ (H1ComplDirichlet q) (H1ComplDirichlet q →L[ℝ] ℝ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

theorem capEnergy_norm : ‖capEnergy q h hc eqv‖≤C := by
  unfold capEnergy
  apply DifferentialGeometry.Analysis.norm_bilinearFromCompletion_le _ (by linarith)
  intro u v
  rw [Real.norm_eq_abs]
  exact fixedVolumeForm_bound q h hc eqv u v

theorem capEnergy_garding (v : H1ComplDirichlet q) :
    C⁻¹*‖v‖^2≤capEnergy q h hc eqv v v+C⁻¹*‖H1ComplDirichletToLp q v‖^2 := by
  let B := capEnergy q h hc eqv
  let J := H1ComplDirichletToLp q
  refine (denseRange_smoothToH1ComplDirichlet q).induction_on (p:=fun x => C⁻¹*‖x‖^2≤capEnergy q h hc eqv x x+C⁻¹*‖H1ComplDirichletToLp q x‖^2) v ?_ ?_
  · apply isClosed_le (continuous_const.mul (continuous_id.norm.pow 2))
    exact (B.continuous.clm_apply continuous_id).add (continuous_const.mul (J.continuous.norm.pow 2))
  · intro u
    rw [capEnergy_smooth,H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    have smooth_norm : ‖smoothToH1ComplDirichlet q u‖=‖u‖ := UniformSpace.Completion.norm_coe _
    have nrm : ‖u‖^2=dirichletMass q u u+dirichletEnergy q u u := by rw [u.norm_sq_eq_inner_self]; rfl
    have mass : ‖smoothToLpDirichlet q u‖^2=dirichletMass q u u := u.norm_smoothToLp_sq
    rw [smooth_norm,nrm,mass,mul_add]
    linarith only [(fixedVolumeForm_comparison q h hc eqv u).1]

variable {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I:=𝓡∂ n) (M:=M) D} {T : ℝ}

theorem exists_material_principal (hg : MetricFamilySmoothOn D G.metric) (sub : Icc (0:ℝ) T⊆D.regular) :
    ∃ C : ℝ, 1≤C ∧ ∃ A : ℝ → H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q,
      (∀ v, AEStronglyMeasurable (fun t => A t v) (timeMeasure T)) ∧
      (∀ t, ‖A t‖≤C) ∧
      (∀ t∈Icc (0:ℝ) T, ∀ v, C⁻¹*‖v‖^2≤⟪A t v,v⟫_ℝ+C⁻¹*‖H1ComplDirichletToLp q v‖^2) ∧
      ∀ t∈Icc (0:ℝ) T, ∀ u v : SmoothScalarDirichlet q,
        ⟪A t (smoothToH1ComplDirichlet q u),smoothToH1ComplDirichlet q v⟫_ℝ=fixedVolumeForm q (G.metric t) u v := by
  obtain ⟨C,hC,eqv⟩ := exists_metric_equivalence_bound_on_icc_of_metricFamilySmoothOn
    G.metric hg (fun _ ht => D.regular_subset (sub ht)) q
  let V := H1ComplDirichlet q
  let B (t : ℝ) : V →L[ℝ] V →L[ℝ] ℝ := if ht : t∈Icc (0:ℝ) T then capEnergy q (G.metric t) hC (eqv t ht) else 0
  let L := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A (t : ℝ) := L.comp (B t)
  have bval {t} (atT : t∈Icc (0:ℝ) T) : B t=capEnergy q (G.metric t) hC (eqv t atT) := dite_eq_left atT
  have ameas (u : V) : AEStronglyMeasurable (fun t => A t u) (timeMeasure T) := by
    apply dualRepresentative_aestronglyMeasurable_of_apply_aestronglyMeasurable (fun t => B t u)
    intro v
    apply DifferentialGeometry.Analysis.AEStronglyMeasurable.clm_apply₂_of_denseRange (F:=B)
      (denseRange_smoothToH1ComplDirichlet q) (denseRange_smoothToH1ComplDirichlet q)
    intro u₀ v₀
    have con := continuousOn_const (c:=dirichletEnergy q u₀ v₀) |>.add
      (dirichletCometricDifferenceForm_time_cont hg q isCompact_Icc sub u₀ v₀)
    refine (con.aestronglyMeasurable measurableSet_Icc).congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t ht
    change _=B t (smoothToH1ComplDirichlet q u₀) (smoothToH1ComplDirichlet q v₀)
    rw [bval ht,capEnergy_smooth]
    rfl
  have rep (t : ℝ) (u v : V) : ⟪A t u,v⟫_ℝ=B t u v := InnerProductSpace.toDual_symm_apply
  have pointwise (t : ℝ) (u v : V) : |B t u v|≤C*‖u‖*‖v‖ := by
    by_cases atT : t∈Icc (0:ℝ) T
    · refine (denseRange_smoothToH1ComplDirichlet q).induction_on
        (p:=fun y => |B t u y|≤C*‖u‖*‖y‖) v
        (isClosed_le (B t u).continuous.abs (continuous_const.mul continuous_norm)) (fun v₀ => ?_)
      refine (denseRange_smoothToH1ComplDirichlet q).induction_on
        (p:=fun x => |B t x (smoothToH1ComplDirichlet q v₀)|≤C*‖x‖*‖smoothToH1ComplDirichlet q v₀‖) u
        (isClosed_le (((B t).flip _).continuous.abs) ((continuous_const.mul continuous_norm).mul continuous_const)) (fun u₀ => ?_)
      rw [bval atT,capEnergy_smooth]
      have nn (x : SmoothScalarDirichlet q) : ‖smoothToH1ComplDirichlet q x‖=‖x‖ := UniformSpace.Completion.norm_coe _
      rw [nn,nn]
      exact fixedVolumeForm_bound q (G.metric t) hC (eqv t atT) u₀ v₀
    · have bz : B t=0 := dite_eq_right atT
      rw [bz]
      change |(0:ℝ)|≤_
      rw [abs_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)
  have bound (t : ℝ) : ‖A t‖≤C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
    intro u
    have e := pointwise t u (A t u)
    rw [←rep,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at e
    by_cases z : ‖A t u‖=0
    · rw [z]; exact mul_nonneg (by linarith) (norm_nonneg _)
    · exact le_of_mul_le_mul_right e (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
  refine ⟨C,hC,A,ameas,bound,fun t ht u => ?_,fun t ht u v => ?_⟩
  · rw [rep,bval ht]
    exact capEnergy_garding q (G.metric t) hC (eqv t ht) u
  · rw [rep,bval ht,capEnergy_smooth]

end Ricci5.Parabolic
