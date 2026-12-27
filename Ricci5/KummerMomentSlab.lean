import Ricci5.ParabolicOrderOneSlab
import Ricci5.KummerSeedPhysicalMoments

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Three actual fibre projections and the angular derivative test on an
entire prescribed slab. The principal Dirichlet form is that of the
chosen reference metric. The nine entries may vary with time. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Manifold ContDiff
namespace Ricci5.Parabolic
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet DifferentialGeometry.Analysis.Sobolev.Hs
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {U : Type*} [MeasurableSpace U] {π : M → U} (q : SmoothRiemannianMetric (𝓡∂ n) M) (hp : Measurable π)
private abbrev Mass := Lp ℝ 2 (riemannianVolumeMeasure (I:=𝓡∂ n) (M:=M) q)
variable {D : RealTimeInterval} {T : ℝ}

def sumMoments (P : Fin 3 → Fin 3 → MomentCoefficients q (baseMap:=π) D) (t : ℝ) : Mass q →L[ℝ] Mass q :=
  ∑ i, ∑ j, (P i j).op q hp t

theorem sumMoments_continuous (P : Fin 3 → Fin 3 → MomentCoefficients q (baseMap:=π) D) :
    ContinuousOn (sumMoments q hp P) D.regular :=
  continuousOn_finsetSum Finset.univ fun i _ => continuousOn_finsetSum Finset.univ fun j _ =>
    (P i j).op_continuous q hp

theorem reference_three_moment_full_slab (Y : TestField (n:=n) (M:=M)) (ht : 0<T)
    (sub : Icc (0:ℝ) T⊆D.regular) (P A : Fin 3 → Fin 3 → MomentCoefficients q (baseMap:=π) D) :
    let J := H1ComplDirichletToLp q
    let dz := dirichletDirectionalDerivativeCLM q Y
    ∃ K : ℝ, 0≤K ∧ ∀ (f : timeL2 (H1ComplDirichlet q) T) (u₀ : Mass q),
      ∃ u : timeL2 (H1ComplDirichlet q) T,
        ‖u‖≤Real.exp ((1+K^2/2)*T)*((‖f‖+‖u₀‖)*2) ∧ ∀ φ : terminalTests (H1ComplDirichlet q) T,
        (∫ t, dirichletEnergyForm q (u t) (φ.val t) -
           ⟪sumMoments q hp P t (J (u t)),J (φ.val t)⟫_ℝ +
           ⟪sumMoments q hp A t (J (u t)),dz (φ.val t)⟫_ℝ ∂timeMeasure T) -
        (∫ t, ⟪J (u t),J (deriv φ.val t)⟫_ℝ ∂timeMeasure T) =
        (∫ t, ⟪f t,φ.val t⟫_ℝ ∂timeMeasure T)+⟪u₀,J (φ.val 0)⟫_ℝ := by
  intro J dz
  let principal := ContinuousLinearMap.id ℝ (H1ComplDirichlet q)-J.adjoint.comp J
  let z (t : ℝ) := (sumMoments q hp A t).adjoint.comp dz-(sumMoments q hp P t).adjoint.comp J
  have cs (B : Fin 3 → Fin 3 → MomentCoefficients q (baseMap:=π) D) (L : H1ComplDirichlet q →L[ℝ] Mass q) :
      ContinuousOn (fun t => (sumMoments q hp B t).adjoint.comp L) (Icc 0 T) :=
    (((ContinuousLinearMap.compL ℝ (H1ComplDirichlet q) (Mass q) (Mass q)).flip L).continuous.comp
      ContinuousLinearMap.adjoint.continuous).comp_continuousOn ((sumMoments_continuous q hp B).mono sub)
  have hz : ContinuousOn z (Icc 0 T) := (cs A dz).sub (cs P J)
  have pp : ∀ x, (1:ℝ)*‖x‖^2≤⟪principal x,x⟫_ℝ+1*‖J x‖^2 := by
    intro x
    simp [principal,inner_sub_left,J.adjoint_inner_left,real_inner_self_eq_norm_sq]
  obtain ⟨K,kp,_,solve⟩ := full_slab_order_one ht J (fun _ => principal) (fun _ => aestronglyMeasurable_const)
    ‖principal‖₊ (Filter.Eventually.of_forall (fun _ => le_rfl)) (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤1)
    (Filter.Eventually.of_forall (fun _ => pp)) z hz
  refine ⟨K,kp,fun f u₀ => ?_⟩
  obtain ⟨u,nu,weak⟩ := solve f u₀
  refine ⟨u,by norm_num at nu ⊢; exact nu,fun φ => ?_⟩
  have same (t : ℝ) : ⟪u t,principal (φ.val t)⟫_ℝ+⟪J (u t),z t (φ.val t)⟫_ℝ=
      dirichletEnergyForm q (u t) (φ.val t) -
      ⟪sumMoments q hp P t (J (u t)),J (φ.val t)⟫_ℝ+
      ⟪sumMoments q hp A t (J (u t)),dz (φ.val t)⟫_ℝ := by
    simp only [principal,z,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      inner_sub_right,ContinuousLinearMap.adjoint_inner_right,dirichletEnergyForm_apply]
    change _=⟪u t,φ.val t⟫_ℝ-⟪J (u t),J (φ.val t)⟫_ℝ- _+_
    ring
  simpa only [same] using weak φ

end Ricci5.Parabolic
