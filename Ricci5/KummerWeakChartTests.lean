import Ricci5.KummerPrescribedCoulomb

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! From global probes to arbitrary compactly supported smooth tests in an active
coordinate neighborhood. The transfer of integrals requires only integrability. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

theorem chart_weight_pos (i : ChartIndex) :
    (2 * ENNReal.ofReal (Complex.normSq i.areaCoefficient) : ENNReal) ≠ 0 := by
  have pos : 0 < Complex.normSq i.areaCoefficient :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (fun e => area_nonzero i (by rw [←e,mul_zero]))
  exact mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr pos).ne'

theorem local_L2_coefficient (i : ChartIndex) [Nonempty i.domain] (w : Lp ℝ 2 flatMeasure) :
    MemLp (fun x => w (i.chart.symm x)) 2 (windowHaar.restrict i.chart.target) := by
  have h := (Lp.memLp w).restrict (s:=i.chart.source)
  rw [flat_chart_restrict] at h
  have k := h.smul_measure (ENNReal.inv_ne_top.mpr (chart_weight_pos i))
  rw [smul_smul,ENNReal.inv_mul_cancel (chart_weight_pos i) (by finiteness),one_smul] at k
  exact k.comp_of_map (i.chart.continuousOn_symm.aemeasurable i.chart.open_target.measurableSet)

theorem weak_chart_integral (i : ChartIndex) [Nonempty i.domain] {F : Resolved → ℝ}
    (hi : Integrable F flatMeasure) (hs : ∀ y, y ∉ i.chart.source → F y = 0) :
    IntegrableOn (F ∘ i.chart.symm) i.chart.target windowHaar ∧
    (∫ y, F y ∂flatMeasure) = 2 * Complex.normSq i.areaCoefficient *
      ∫ x in i.chart.target, F (i.chart.symm x) ∂windowHaar := by
  have h : Integrable F (flatMeasure.restrict i.chart.source) := hi.restrict
  rw [flat_chart_restrict,integrable_smul_measure (chart_weight_pos i) (by finiteness)] at h
  have hm : AEMeasurable i.chart.symm (windowHaar.restrict i.chart.target) := i.chart.continuousOn_symm.aemeasurable i.chart.open_target.measurableSet
  refine ⟨(integrable_map_measure h.aestronglyMeasurable hm).mp h,?_⟩
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hs,flat_chart_restrict,
    integral_smul_measure,integral_map hm h.aestronglyMeasurable,ENNReal.toReal_mul,
    ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (Complex.normSq_nonneg _),smul_eq_mul]

def chartPatch (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain] : Set C2 :=
  i.chart.target ∩ i.chart.symm ⁻¹' (i.active M.atlas.S)

theorem chartPatch_open (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain] :
    IsOpen (M.chartPatch i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem (i.chart.open_target.mem_nhds hx.1)
    ((i.chart.symm.continuousAt hx.1).preimage_mem_nhds ((i.active_open _).mem_nhds hx.2))

theorem chartPatch_center (M : IndependentMarking) (y : Resolved) :
    let F := M.atlas.frame y
    letI : Nonempty F.index.domain := ⟨F.parameter⟩
    F.parameter.val ∈ M.chartPatch F.index := by
  intro F
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  refine ⟨frame_parameter_mem_target F,?_⟩
  change F.chart.symm F.parameter.val ∈ F.index.active M.atlas.S
  rw [frame_inverse_parameter]
  exact M.atlas.frame_active y

theorem lift_chart_test {y : Resolved} (F : SurfaceFrame y) {φ : C2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ F.chart.target) :
    ∃ r : Probe, tsupport r.val ⊆ F.chart.source ∧
      EqOn (inCoordinates F r.val) φ F.chart.target := by
  classical
  let K := F.chart.symm '' tsupport φ
  have ck : IsCompact K := hc.image_of_continuousOn (F.chart.continuousOn_symm.mono hs)
  have sub : K ⊆ F.chart.source := image_subset_iff.mpr fun _ hx => F.chart.map_target (hs hx)
  let f : Resolved → ℝ := F.chart.source.indicator (φ ∘ F.chart)
  have sf : tsupport f ⊆ K := by
    apply closure_minimal _ ck.isClosed
    intro z hz
    by_cases h : z ∈ F.chart.source
    · refine ⟨F.chart z,subset_tsupport φ ?_,F.chart.left_inv h⟩
      simpa only [mem_support,f,indicator_of_mem h,comp_apply] using hz
    exact (hz (indicator_of_notMem h _)).elim
  have sm : ScalarSmoothOnK3 f := by
    intro z
    by_cases h : z ∈ F.chart.source
    · have c := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds h)
      apply (hφ.contDiffAt.contMDiffAt.comp z c).congr_of_eventuallyEq
      filter_upwards [F.chart.open_source.mem_nhds h] with q hq
      exact indicator_of_mem hq _
    exact (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun hz => h (sub (sf hz))))
  refine ⟨⟨f,sm⟩,sf.trans sub,?_⟩
  intro x hx
  change f (F.chart.symm x) = φ x
  unfold f
  rw [indicator_of_mem (F.chart.map_target hx),comp_apply,F.chart.right_inv hx]

theorem chartTest_off (P : BackgroundScale) {f : Resolved → ℝ}
    {y : Resolved} (hy : y ∉ tsupport f) : chartTest P f y = 0 := by
  let F := P.frame y
  have h : f =ᶠ[𝓝 (F.chart.symm F.parameter.val)] 0 := by
    rw [frame_inverse_parameter]; exact notMem_tsupport_iff_eventuallyEq.mp hy
  have g : inCoordinates F f =ᶠ[𝓝 F.parameter.val] fun _ => (0:ℝ) :=
    h.comp_tendsto (F.chart.symm.continuousAt (frame_parameter_mem_target F)).tendsto
  unfold chartTest
  change fderiv ℝ (inCoordinates F f) F.parameter.val = 0
  rw [g.fderiv_eq]
  simp

end Ricci5.Kummer.Forms.IndependentMarking
