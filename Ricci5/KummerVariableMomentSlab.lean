import Ricci5.CapWeakUniqueness
import Ricci5.ParabolicCoupledGarding
import Ricci5.ParabolicCoupledOperator
import Ricci5.CapCometricSlab
import Ricci5.ParabolicFiniteSlab
import Ricci5.KummerMomentSlab

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Full-slab existence and uniqueness of energy solutions for a finite system on a compact material cap.
The diffusion is the actual inverse metric in the reference volume, and all
matrix entries may contain three-by-three fibre integral operators. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal
namespace Ricci5.Parabolic
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.Dirichlet DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet DifferentialGeometry.Analysis.Sobolev.Hs
open DifferentialGeometry.Integral.Measure

variable {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {U : Type*} [MeasurableSpace U] {π : M → U} (q : SmoothRiemannianMetric (𝓡∂ n) M)
    (hp : Measurable π) {D : RealTimeInterval} (G : MetricConnectionFamilyOn (I:=𝓡∂ n) (M:=M) D)
    (Y : TestField (n:=n) (M:=M)) {T : ℝ}
private abbrev Mass := Lp ℝ 2 (riemannianVolumeMeasure (I:=𝓡∂ n) (M:=M) q)
abbrev ThreeMomentMatrix (ι : Type*) := ι → ι → Fin 3 → Fin 3 → MomentCoefficients q (baseMap:=π) D

def MaterialMomentSystem (P Q : ThreeMomentMatrix q (π:=π) (D:=D) ι) (T : ℝ) : Prop :=
  let J := H1ComplDirichletToLp q
  let I := blockDiag ι J
  let dz := dirichletDirectionalDerivativeCLM q Y
  ∀ R : ι → ι → ℝ → H1ComplDirichlet q →L[ℝ] Mass q, (∀ i j, ContinuousOn (R i j) (Icc 0 T)) →
  let Z (i j : ι) (t : ℝ) := R i j t+(sumMoments q hp (Q i j) t).adjoint.comp dz-(sumMoments q hp (P i j) t).adjoint.comp J
  ∃ (C : ℝ) (A : ℝ → H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q), 1≤C ∧
    (∀ t∈Icc (0:ℝ) T, ∀ v, C⁻¹*‖v‖^2≤⟪A t v,v⟫_ℝ+C⁻¹*‖J v‖^2) ∧
    (∀ t∈Icc (0:ℝ) T, ∀ u v : SmoothScalarDirichlet q,
      ⟪A t (smoothToH1ComplDirichlet q u),smoothToH1ComplDirichlet q v⟫_ℝ=
        ∫ x, (G.metric t).inner x (gradFun (I:=𝓡∂ n) (G.metric t) u.toFun x)
          (gradFun (I:=𝓡∂ n) (G.metric t) v.toFun x) ∂riemannianVolumeMeasure (I:=𝓡∂ n) (M:=M) q) ∧
    ∃ K : ℝ, 0≤K ∧ ∀ (f : timeL2 (EnergyProduct ι (H1ComplDirichlet q)) T) (u₀ : EnergyProduct ι (Mass q)),
      ∃ u : timeL2 (EnergyProduct ι (H1ComplDirichlet q)) T,
        ‖u‖≤Real.exp ((C⁻¹+K^2/(2*C⁻¹))*T)*((‖f‖+‖u₀‖)*max (C⁻¹/2)⁻¹ 2) ∧
        BlockWeak J (coupledOperator J A Z) f u₀ u ∧
        (∀ v, BlockWeak J (coupledOperator J A Z) f u₀ v → v=u) ∧
        (∀ i : ι, ∃ U : ℝ → Mass q, ContinuousOn U (Icc (0:ℝ) T) ∧ U 0=u₀ i ∧
          U =ᵐ[timeMeasure T] (fun t => J (u t i)) ∧ ∀ a b,
            a∈Icc (0:ℝ) T → b∈Icc (0:ℝ) T →
            ‖U b‖^2-‖U a‖^2=∫ t in a..b, 2*⟪u t i,f t i-((coupledOperator J A Z t).adjoint (u t)) i⟫_ℝ) ∧
        ∀ φ : terminalTests (EnergyProduct ι (H1ComplDirichlet q)) T,
          (∫ t, (∑ i, ⟪u t i,A t (φ.val t i)⟫_ℝ) +
            (∑ i, ∑ j, (⟪J (u t i),R i j t (φ.val t j)⟫_ℝ + ⟪sumMoments q hp (Q i j) t (J (u t i)),dz (φ.val t j)⟫_ℝ-
                        ⟪sumMoments q hp (P i j) t (J (u t i)),J (φ.val t j)⟫_ℝ)) ∂timeMeasure T) -
          (∫ t, ⟪I (u t),I (deriv φ.val t)⟫_ℝ ∂timeMeasure T) =
          (∫ t, ⟪f t,φ.val t⟫_ℝ ∂timeMeasure T)+⟪u₀,I (φ.val 0)⟫_ℝ

theorem material_moment_system (hg : MetricFamilySmoothOn D G.metric) (ht : 0<T)
    (sub : Icc (0:ℝ) T⊆D.regular) (P Q : ThreeMomentMatrix q (π:=π) (D:=D) ι) :
    MaterialMomentSystem q hp G Y P Q T := by
  intro R cR
  obtain ⟨C,hC,A,am,bd,ell,symbol⟩ := exists_material_principal q hg sub
  let J := H1ComplDirichletToLp q
  let dz := dirichletDirectionalDerivativeCLM q Y
  let Z (i j : ι) (t : ℝ) := R i j t+(sumMoments q hp (Q i j) t).adjoint.comp dz-(sumMoments q hp (P i j) t).adjoint.comp J
  have cs (F : Fin 3 → Fin 3 → MomentCoefficients q (baseMap:=π) D) (L : H1ComplDirichlet q →L[ℝ] Mass q) :
      ContinuousOn (fun t => (sumMoments q hp F t).adjoint.comp L) (Icc 0 T) :=
    (((ContinuousLinearMap.compL ℝ (H1ComplDirichlet q) (Mass q) (Mass q)).flip L).continuous.comp
      ContinuousLinearMap.adjoint.continuous).comp_continuousOn ((sumMoments_continuous q hp F).mono sub)
  have cZ (i j : ι) : ContinuousOn (Z i j) (Icc 0 T) := ((cR i j).add (cs (Q i j) dz)).sub (cs (P i j) J)
  have aeT : ∀ᵐ t ∂timeMeasure T, t∈Icc (0:ℝ) T := ae_restrict_mem measurableSet_Icc
  have pos : 0<C := by linarith
  obtain ⟨K,hK,solve⟩ := finite_order_one_full_slab ht J A am ⟨C,pos.le⟩
    (Filter.Eventually.of_forall bd) (inv_pos.mpr pos) (inv_nonneg.mpr pos.le)
    (aeT.mono fun t atT => ell t atT) Z cZ
  refine ⟨C,A,hC,ell,fun t atT u v => (symbol t atT u v).trans (fixedVolumeForm_integral q _ u v),K,hK,?_⟩
  intro f u₀
  obtain ⟨u,nu,weak⟩ := solve f u₀
  obtain ⟨cm,D₀,cb⟩ := coupledOperator_bounds J A am (C:=C) (Filter.Eventually.of_forall bd) Z cZ
  have self : BlockWeak J (coupledOperator J A Z) f u₀ u := by
    intro φ
    simpa only [coupledOperator_form] using weak φ
  obtain ⟨D₁,nn,lower⟩ := coupledOperator_garding J A (inv_pos.mpr pos) (inv_nonneg.mpr pos.le)
    (aeT.mono fun t atT => ell t atT) Z cZ
  refine ⟨u,nu,self,?_,component_energy_identity q ht (coupledOperator J A Z) cm cb u f u₀ self,fun φ => ?_⟩
  · exact fun v hv => block_weak_unique q ht (coupledOperator J A Z) cm cb nn lower hv self
  have terms (t : ℝ) (i : ι) : ⟪J (u t i),∑ j, Z i j t (φ.val t j)⟫_ℝ=
      ∑ j, (⟪J (u t i),R i j t (φ.val t j)⟫_ℝ + ⟪sumMoments q hp (Q i j) t (J (u t i)),dz (φ.val t j)⟫_ℝ-
            ⟪sumMoments q hp (P i j) t (J (u t i)),J (φ.val t j)⟫_ℝ) := by
    simp only [inner_sum,Z,ContinuousLinearMap.add_apply,inner_add_right,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right]
  simpa only [terms] using weak φ

end Ricci5.Parabolic
