import Ricci5.KummerPrescribedSeedSlab
import DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The scalar heat equation for the physical, moving Fourier cap over
an entire prescribed preterminal slab. The L² bound may depend on the
slab. Tests use the changing Riemannian volume and the material metric. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Bundle Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace Ricci5.Kummer.MovingDisk
open RealGeometry CircleHeat DifferentialGeometry Ricci5.Parabolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.Dirichlet DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

private local instance {b : Tip} {A : Circle → Cut} {hA : SmoothCut A} :
    MeasurableSpace (AxialTruncation b A hA) := borel _
private local instance {b : Tip} {A : Circle → Cut} {hA : SmoothCut A} :
    BorelSpace (AxialTruncation b A hA) := ⟨rfl⟩

theorem material_scalar_full_slab (b : Tip) {A : Circle → Cut} (hA : SmoothCut A) {B : ℝ × Circle → Cut}
    (sm : SmoothTimeCut B) (g : ℝ → SmoothRiemannianMetric axialModel (AxialPatch b))
    (D : RealTimeInterval) {T : ℝ} (ht : 0<T) (sub : Icc (0:ℝ) T⊆D.regular)
    (hg : MetricFamilySmoothOn D (materialMetric b hA sm g)) :
    let G := materialConnection b hA sm g D
    let q := G.metric 0
    ∃ (Bv C : ℝ), 0≤C ∧ ∃ hX : ∀ t∈Ico (0:ℝ) T, ∀ x, (G.metric t).inner x 0 0≤0,
      ∃ htr : ∀ t∈Ico (0:ℝ) T, ∀ x, |traceTimeDerivMetric (I:=𝓡∂ 5) G.metric t x|≤Bv,
      ∀ f₀ : Lp ℝ 2 (riemannianVolumeMeasure (I:=𝓡∂ 5) (M:=AxialTruncation b A hA) q),
      ∃ u : timeL2 (H1ComplDirichlet q) T,
        IsIntegratedWeakSolution (G:=G) hg ht.le sub (fun _ => 0) (fun _ => 0) 0 Bv hX htr f₀ u ∧
        ‖u‖^2≤C*‖f₀‖^2 := by
  intro G q
  change MetricFamilySmoothOn D G.metric at hg
  have htrace := (continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
    D.regular_isOpen (fun α i j => hg.chartGramMatrix_contDiffOn (G:=G) Subset.rfl α i j)).mono
      (Set.prod_mono sub (Subset.rfl : (univ : Set (AxialTruncation b A hA))⊆univ))
  obtain ⟨Bv,bound⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn htrace
  have htr : ∀ t∈Ico (0:ℝ) T, ∀ x, |traceTimeDerivMetric (I:=𝓡∂ 5) G.metric t x|≤Bv :=
    fun t mt x => bound (t,x) ⟨Ico_subset_Icc_self mt,mem_univ x⟩
  have hX : ∀ t∈Ico (0:ℝ) T, ∀ x, (G.metric t).inner x 0 0≤0 := by simp
  have hXc : ContinuousOn (fun p : ℝ × AxialTruncation b A hA =>
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin 5)) p.2 (0:TangentSpace (𝓡∂ 5) p.2) :
        TangentBundle (𝓡∂ 5) (AxialTruncation b A hA))) (Icc (0:ℝ) T ×ˢ univ) :=
    (continuous_zeroSection ℝ).comp_continuousOn continuous_snd.continuousOn
  obtain ⟨C,hC,solve⟩ := exists_uniform_dirichlet_integrated_weak_solution_norm_sq_le (q:=q) (G:=G)
    hg ht sub (fun _ => 0) hXc (fun _ => 0) continuousOn_const 0 Bv hX htr (by simp)
  exact ⟨Bv,C,hC,hX,htr,solve⟩

end Ricci5.Kummer.MovingDisk
