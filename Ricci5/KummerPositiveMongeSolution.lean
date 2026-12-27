import Ricci5.KummerPicardChartJets
import Ricci5.KummerC2MongeLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The untruncated smooth Poisson iterates determine one positive C²
solution of the full determinant equation on the whole resolved Kummer
surface. The equality holds in the actual canonical Hermitian frame. -/
noncomputable section
open Set Function Filter Topology Metric MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms RadialHodge

theorem normalized_monge_solution_of_iterates {α : ℝ} (hα : 0<α) (hu : 368*α≤1) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ [MeasurableSpace Resolved] (μ : Measure Resolved) [IsFiniteMeasure μ]
        [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] (u : ℕ → Resolved → ℝ),
        (∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (u n)) → u 0=(fun _ => 0) →
        (∀ n x, mongeLinear P (u (n+1)) x=scalarSeed P μ x-mongeDensity P (u n) 0 x) →
        ∀ base : Resolved, let v := normalizedPotential (picardIncrement u) base
          v base=0 ∧ PositivePotential P v ∧
          (∀ y (F : SurfaceFrame y), ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val) ∧
          ∀ y, mongeDensity P v 1 y=massConstant P μ*(P.relativeDensity y)⁻¹ := by
  obtain ⟨r,hr,charts⟩ := picard_potential_cover hα hu
  obtain ⟨s,C,hs,_,conv⟩ := picard_uniform_convergence hα hu
  obtain ⟨t,H,J,ht,_,_,posit⟩ := picard_positive_energy hα hu (show (0:ℝ)<1 by norm_num)
  refine ⟨min r (min s t),lt_min hr (lt_min hs ht),?_⟩
  intro R hR P ha hS _ μ _ _ _ u sm ini eqn base
  obtain ⟨rr,st⟩ := lt_min_iff.mp hR.2
  obtain ⟨ss,tt⟩ := lt_min_iff.mp st
  have c := charts R ⟨hR.1,rr⟩ P ha hS μ u sm ini eqn
  have cover (y) : Nonempty (PotentialSeriesChart (picardIncrement u) y) := by
    obtain ⟨_,_,_,_,D,_,_⟩ := c y
    exact ⟨D⟩
  let v := normalizedPotential (picardIncrement u) base
  have jets (y : Resolved) (F : SurfaceFrame y) :
      ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val ∧
        Tendsto (fun n => fderiv ℝ (fderiv ℝ (inCoordinates F (u n))) F.parameter.val) atTop
          (𝓝 (fderiv ℝ (fderiv ℝ (inCoordinates F v)) F.parameter.val)) := by
    obtain ⟨c,h,ok,ne,D,ch,rad⟩ := c y
    letI : Nonempty (patchIndex c).domain := ne
    exact raw_jets_in_frame ok sm ini cover D ch rad base F
  have entries (y : Resolved) (a b : C2) := tendsto_potential_entries (P.frame y)
    (fun n => (smooth_inCoordinates (sm n) (P.frame y)).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))) (jets y _).1 (jets y _).2 a b
  obtain ⟨_,_,_,dens,_⟩ := conv R ⟨hR.1,ss⟩ P ha hS μ u sm ini eqn
  have density (y) : mongeDensity P v 1 y=massConstant P μ*(P.relativeDensity y)⁻¹ := by
    have a := tendsto_nhds_unique (density_of_entry_limit P (entries y) 1) (dens.tendsto_at y)
    change mongeDensity P v 1 y=1+(massConstant P μ*(P.relativeDensity y)⁻¹-1) at a
    linarith only [a]
  have allp (n) := (posit R ⟨hR.1,tt⟩ P ha hS μ u sm ini eqn n).1
  refine ⟨normalizedPotential_base _ _,fun y => positive_of_entry_limit P sm allp (entries y) ?_,
    fun y F => (jets y F).1,density⟩
  rw [density]
  exact mul_pos (massConstant_pos P μ) (inv_pos.mpr (P.relativeDensity_positive y))

theorem positive_monge_solution_of_iterates {α : ℝ} (hα : 0<α) (hu : 368*α≤1) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ [MeasurableSpace Resolved] (μ : Measure Resolved) [IsFiniteMeasure μ]
        [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] (u : ℕ → Resolved → ℝ),
        (∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (u n)) → u 0=(fun _ => 0) →
        (∀ n x, mongeLinear P (u (n+1)) x=scalarSeed P μ x-mongeDensity P (u n) 0 x) →
        ∀ base : Resolved, ∃ v : Resolved → ℝ, v base=0 ∧ PositivePotential P v ∧
          (∀ y (F : SurfaceFrame y), ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val) ∧
          ∀ y, mongeDensity P v 1 y=massConstant P μ*(P.relativeDensity y)⁻¹ := by
  obtain ⟨r,hr,sol⟩ := normalized_monge_solution_of_iterates hα hu
  refine ⟨r,hr,?_⟩
  intro R hR P ha hs _ μ _ _ _ u sm ini eqn base
  exact ⟨_,sol R hR P ha hs μ u sm ini eqn base⟩

end Ricci5.Kummer.Variational
