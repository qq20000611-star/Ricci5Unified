import Ricci5.KummerExactWedgeIntegral
import Ricci5.KummerLocalizedMonge
import Ricci5.KummerMetricDivergence
import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
import Mathlib.Geometry.Manifold.PartitionOfUnity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compactly supported polarized determinant integrals in a single
active chart of the resolved Kummer surface, with its metric volume. -/
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter Topology
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm Forms CapMetric RadialHodge
open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace R4 := borel R4
private local instance : BorelSpace R4 := ⟨rfl⟩
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

/-- Both coordinate potentials extend smoothly across the boundary of the
chart, while the first one is supported in the compact coordinate image. -/
private theorem extend_coordinate_pair {y : Resolved} (F : SurfaceFrame y) {f g : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (hg : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) g)
    (hs : tsupport f⊆F.chart.source) :
    ∃ u v : C2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
      tsupport u⊆F.chart '' tsupport f ∧ ∀ p∈F.chart '' tsupport f,
        u=ᶠ[𝓝 p] inCoordinates F f ∧ v=ᶠ[𝓝 p] inCoordinates F g := by
  let K := F.chart '' tsupport f
  have hK : IsCompact K := (isClosed_tsupport f).isCompact.image_of_continuousOn
    (F.chart.continuousOn.mono hs)
  have inside : K⊆F.chart.target := by
    rintro p ⟨x,hx,rfl⟩; exact F.chart.map_source (hs hx)
  obtain ⟨χ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,C2)
    F.chart.open_target.isClosed_compl hK.isClosed (disjoint_left.mpr (fun _ hn hk => hn (inside hk)))
    (n:=(⊤ : ℕ∞))
  let ext (a : Resolved → ℝ) := fun q => χ q*inCoordinates F a q
  have smooth (a : Resolved → ℝ) (ha : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) a) :
      ContDiff ℝ (⊤ : ℕ∞) (ext a) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p∈F.chart.target
    · exact χ.contMDiff.contDiff.contDiffAt.mul
        ((ha.comp_contMDiffOn (realChart_symm_smooth F)).contDiffOn.contDiffAt (F.chart.open_target.mem_nhds hp))
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet hp)] with q hq
      simp only [ext,hq,zero_mul]
  have germ (a : Resolved → ℝ) (p : C2) (hp : p∈K) : ext a=ᶠ[𝓝 p] inCoordinates F a := by
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hp)] with q hq
    simp only [ext,hq,one_mul]
  refine ⟨ext f,ext g,smooth _ hf,smooth _ hg,?_,fun p hp => ⟨germ _ p hp,germ _ p hp⟩⟩
  refine closure_minimal ?_ hK.isClosed
  intro p hp
  by_contra no
  apply hp
  by_cases ht : p∈F.chart.target
  · have hn : F.chart.symm p∉tsupport f := fun hx => no ⟨_,hx,F.chart.right_inv ht⟩
    change χ p*f (F.chart.symm p)=0
    rw [image_eq_zero_of_notMem_tsupport hn,mul_zero]
  · change χ p*inCoordinates F f p=0
    rw [h0.self_of_nhdsSet _ ht,zero_mul]

private theorem ext_target_iff {y α : Resolved} (F : SurfaceFrame y)
    (hc : chartAt ComplexPlane α=F.chart) (p : C2) :
    toR4 p∈(extChartAt realModel α).target ↔ p∈F.chart.target := by
  rw [extChartAt_target,hc]
  change (toR4.symm (toR4 p)∈F.chart.target ∧ toR4 p∈Set.range realModel) ↔ _
  rw [toR4.symm_apply_apply]
  exact and_iff_left ⟨p,rfl⟩

theorem integral_mixed_of_chart_support (P : BackgroundScale) {y α : Resolved} (F : SurfaceFrame y)
    (hc : chartAt ComplexPlane α=F.chart) {f g : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (hg : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) g)
    (hs : tsupport f⊆F.chart.source∩F.index.active P.S) :
    (∫ x, mixedDensity P f g x ∂riemannianVolumeMeasure (I:=realModel) (M:=Resolved) (smoothMetric P))=0 := by
  classical
  let K := F.chart '' tsupport f
  have hsrc : tsupport f⊆F.chart.source := fun x hx => (hs hx).1
  have hK : IsCompact K := (isClosed_tsupport f).isCompact.image_of_continuousOn (F.chart.continuousOn.mono hsrc)
  obtain ⟨u,v,su,sv,hu,same⟩ := extend_coordinate_pair F hf hg hsrc
  let W := fun p => formPfCross (dOne (dc u) p) (dOne (dc v) p)
  have outside (p : C2) (hn : p∉K) : W p=0 := by
    have zero := notMem_tsupport_iff_eventuallyEq.mp (fun h => hn (hu h))
    change formPfCross (dOne (dc u) p) _=0
    rw [ddc_zero_of_germ zero]; simp [formPfCross,formPf,pf]
  let η : Measure R4 := modelHaar (E:=R4)
  let μ : Measure C2 := η.map toR4.symm
  letI : η.IsAddHaarMeasure := modelHaar_isAddHaarMeasure
  letI : μ.IsAddHaarMeasure := toR4.symm.isAddHaarMeasure_map η
  have cu : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport _) hu
  have cdu : HasCompactSupport (dc u) := (cu.fderiv ℝ).mono (by
    intro q hq hz; apply hq; simp [dc,hz])
  have whole : (∫ p, W p ∂μ)=0 := integral_exact_mixed μ
    (contDiff_iff_contDiffAt.mpr fun x => dc_smooth_at_point su.contDiffAt) cdu
    (contDiff_iff_contDiffAt.mpr fun x => dc_smooth_at_point sv.contDiffAt)
  have outside_ext (ξ : R4) (hn : ξ∉(extChartAt realModel α).target) : W (toR4.symm ξ)=0 := by
    apply outside
    rintro ⟨x,hx,eqn⟩
    have h := (ext_target_iff F hc (toR4.symm ξ)).mpr (eqn ▸ F.chart.map_source (hsrc hx))
    exact hn (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using h)
  have coefficient (p : C2) (ht : p∈F.chart.target) :
      chartDensity (smoothMetric P) α (F.chart.symm p)*mixedDensity P f g (F.chart.symm p)=W p := by
    by_cases h : p∈K
    · obtain ⟨x,hx,eqn⟩ := h
      have base : F.chart.symm p=x := eqn ▸ F.chart.left_inv (hsrc hx)
      letI : Nonempty F.index.domain := ⟨F.parameter⟩
      obtain ⟨q,hq⟩ := F.index.source_rep (hsrc hx)
      let G : SurfaceFrame x := ⟨F.index,q,hq⟩
      have coord : G.parameter.val=p := G.value.symm.trans eqn
      have h1 : u=ᶠ[𝓝 G.parameter.val] inCoordinates G f := coord ▸ (same p ⟨x,hx,eqn⟩).1
      have h2 : v=ᶠ[𝓝 G.parameter.val] inCoordinates G g := coord ▸ (same p ⟨x,hx,eqn⟩).2
      rw [base,active_volume_density P G hc (hs hx).2,mixed_in_frame P hf hg G (hs hx).2]
      change _=formPfCross (dOne (dc u) p) (dOne (dc v) p)
      rw [←coord,ddc_eval_germ h1,ddc_eval_germ h2]
      have nd := (Wirtinger.chart_hessian_det_pos P G.index G.parameter).ne'
      field_simp [nd]
      rfl
    · have hn : F.chart.symm p∉tsupport f := fun hx => h ⟨_,hx,F.chart.right_inv ht⟩
      rw [mixed_zero_off_support P hf hg hn,mul_zero,outside p h]
  rw [DifferentialGeometry.Analysis.Sobolev.Chart.integral_eq_integral_chartDensity_of_support_in_chart
    (smoothMetric P) α (mixedDensity_smooth P hf hg).continuous.measurable (fun x hx =>
      mixed_zero_off_support P hf hg (fun h => hx (hc ▸ hsrc h)))]
  calc
    _ = ∫ ξ in (extChartAt realModel α).target, W (toR4.symm ξ) ∂η := by
      apply setIntegral_congr_fun (isOpen_extChartAt_target α).measurableSet
      intro ξ hξ
      obtain ⟨p,rfl⟩ := toR4.surjective ξ
      dsimp only
      rw [extended_inverse F hc,toR4.symm_apply_apply]
      exact coefficient p ((ext_target_iff F hc p).mp hξ)
    _ = ∫ ξ, W (toR4.symm ξ) ∂η := setIntegral_eq_integral_of_forall_compl_eq_zero outside_ext
    _ = ∫ p, W p ∂μ := (integral_map_equiv toR4.symm.toHomeomorph.toMeasurableEquiv W).symm
    _ = 0 := whole
end Ricci5.Kummer.RealGeometry
