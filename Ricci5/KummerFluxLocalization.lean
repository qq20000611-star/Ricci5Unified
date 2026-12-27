import Ricci5.KummerFlatFlux

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compact support of localized coordinate fluxes, including at the chart boundary. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open RealCoordinates

theorem localized_flux {V : RealFlux} (hV : SmoothFlux V) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) {y : Resolved} (F : SurfaceFrame y)
    (hs : tsupport f ⊆ F.chart.source) (k : Fin 4) :
    let b := fluxChart (cutFlux V f) F.index k
    ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ F.chart '' tsupport f := by
  intro b
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  have hc := (isClosed_tsupport f).isCompact.image_of_continuousOn (F.chart.continuousOn.mono hs)
  have sub : tsupport b ⊆ F.chart '' tsupport f := by
    refine closure_minimal ?_ hc.isClosed
    intro x hx
    by_cases h : x ∈ F.index.domain
    · have ht : x ∈ F.chart.target := F.index.chart_target.symm ▸ h
      refine ⟨F.chart.symm x,?_,F.chart.right_inv ht⟩
      by_contra no
      apply hx
      unfold b
      rw [cutFlux_eval,show f (F.index.chart.symm x) = 0 from image_eq_zero_of_notMem_tsupport no,zero_mul]
    exact (hx (by simp [b,fluxChart,h])).elim
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hc.of_isClosed_subset (isClosed_tsupport _) sub,sub⟩
  intro x
  by_cases h : x ∈ F.index.domain
  · exact cutFlux_smooth hV hf (F.index.atParam ⟨x,h⟩) k
  have no : x ∉ tsupport b := by
    intro hx
    obtain ⟨z,hz,rfl⟩ := sub hx
    apply h
    exact F.index.chart_target ▸ (F.chart.map_source (hs hz))
  exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp no)

theorem chartDiv_stokes {b : Fin 4 → C2 → ℝ} (hb : ∀ k, ContDiff ℝ ∞ (b k))
    (hc : ∀ k, HasCompactSupport (b k)) : (∫ x, chartDiv b x ∂windowHaar) = 0 := by
  have hi (k) : Integrable (fun x => fderiv ℝ (b k) x (tangentBasis k)) windowHaar :=
    ((hb k).continuous_fderiv (by simp)).clm_apply continuous_const
      |>.integrable_of_hasCompactSupport ((hc k).fderiv_apply ℝ _)
  have zero (k) : (∫ x, fderiv ℝ (b k) x (tangentBasis k) ∂windowHaar) = 0 := by
    have eqn := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=windowHaar)
      (f:=fun _ => (1:ℝ)) (g:=b k) (v:=tangentBasis k) (by simp)
      (by simpa only [one_mul] using hi k)
      (by simpa using (hb k).continuous.integrable_of_hasCompactSupport (hc k))
      (fun x _ => differentiableAt_const _) (fun x _ => (hb k).differentiable (by simp) x)
    simpa using eqn
  unfold chartDiv
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [zero]

theorem localized_divergence_stokes (P : BackgroundScale) {V : RealFlux} (hV : SmoothFlux V)
    {d : Resolved → ℝ} {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) {y : Resolved} (F : SurfaceFrame y)
    (hs : tsupport f ⊆ F.chart.source) (hd : EqOn d (divIn V F) F.chart.source) :
    Continuous (weightedDiv P f V d) ∧
    (∫ z, weightedDiv P f V d z ∂flatMeasure) = 0 := by
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  let b := fluxChart (cutFlux V f) F.index
  have loc := localized_flux hV hf F hs
  have zero : (∫ x, chartDiv b x ∂windowHaar) = 0 :=
    chartDiv_stokes (fun k => (loc k).1) (fun k => (loc k).2.1)
  have outside (x) (hx : x ∉ F.index.chart.target) : chartDiv b x = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have no : x ∉ tsupport (b k) := by
      intro h
      obtain ⟨z,hz,rfl⟩ := (loc k).2.2 h
      exact hx (F.chart.map_source (hs hz))
    have h : b k =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp no
    rw [h.fderiv_eq]
    simp
  have hcut : EqOn (weightedDiv P f V d) (divIn (cutFlux V f) F) F.chart.source := by
    intro z hz
    obtain ⟨p,hp⟩ := F.index.source_rep hz
    let G : SurfaceFrame z := ⟨F.index,p,hp⟩
    have eq : F.chart z = G.parameter.val := G.value
    rw [divIn,eq]
    apply cutFlux_product_at P hV hf G
    rw [hd hz,divIn,eq]
  have cont : Continuous (weightedDiv P f V d) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ F.chart.source
    · apply (divIn_smooth (cutFlux_smooth hV hf) F hz).continuousAt.congr
      filter_upwards [F.chart.open_source.mem_nhds hz] with x hx using (hcut hx).symm
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds (show z ∈ (tsupport f)ᶜ from
      fun h => hz (hs h))] with x hx using (weightedDiv_off P V d hx).symm
  refine ⟨cont,?_⟩
  have hs' (z) (hz : z ∉ F.index.chart.source) : weightedDiv P f V d z = 0 :=
    weightedDiv_off P V d (fun h => hz (hs h))
  rw [flat_chart_integral F.index cont.measurable hs']
  have eq : (∫ x in F.index.chart.target, weightedDiv P f V d (F.index.chart.symm x) ∂windowHaar) =
      ∫ x, chartDiv b x ∂windowHaar := by
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero outside]
    apply setIntegral_congr_fun F.index.chart.open_target.measurableSet
    intro x hx
    let p : F.index.domain := ⟨x,F.index.chart_target ▸ hx⟩
    dsimp only
    rw [show F.index.chart.symm x = F.index.param p from F.index.chart_symm_param p]
    rw [hcut (F.index.atParam p).in_source,divIn,show F.chart (F.index.param p) = p.val from
      (F.index.atParam p).value]
  rw [eq,zero,mul_zero]

theorem integral_weightedDiv_chart (P : BackgroundScale) {V : RealFlux} (hV : SmoothFlux V)
    {d : Resolved → ℝ} (hd : IsFlatDivergence V d) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) {y : Resolved} (F : SurfaceFrame y)
    (hs : tsupport f ⊆ F.chart.source) :
    (∫ z, weightedDiv P f V d z ∂flatMeasure) = 0 := by
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  apply (localized_divergence_stokes P hV hf F hs ?_).2
  intro z hz
  obtain ⟨p,hp⟩ := F.index.source_rep hz
  let G : SurfaceFrame z := ⟨F.index,p,hp⟩
  rw [hd G,divIn,show F.chart z = G.parameter.val from G.value]

end Ricci5.Kummer.Forms.IndependentMarking
