import Ricci5.KummerPotentialExtension

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exactness of every smooth closed real one-form on the actual compact
resolution. No topological vanishing assumption is required. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)

theorem potential_continuousAt {a : RealCovector} {f : Resolved → ℝ} {y : Resolved}
    (h : PotentialAt a f y) : ContinuousAt f y := by
  obtain ⟨F⟩ := surfaceFrame_nonempty y
  have ch : ContinuousAt (inCoordinates F f) (F.chart y) := F.value.symm ▸ (h F).continuousAt
  apply (ch.comp (F.chart.continuousAt F.in_source)).congr
  filter_upwards [F.chart.open_source.mem_nhds F.in_source] with z hz
  simp only [inCoordinates,comp_apply,F.chart.left_inv hz]

theorem localPotential_unique {a : RealCovector} {g f h : Resolved → ℝ} {y : Resolved}
    (hf : ∀ᶠ z in 𝓝 y, LocalPotential a g f z) (hh : ∀ᶠ z in 𝓝 y, LocalPotential a g h z) :
    f y = h y := by
  by_contra ne
  have cf := potential_continuousAt hf.self_of_nhds.1
  have ch := potential_continuousAt hh.self_of_nhds.1
  have no : ∀ᶠ z in 𝓝 y, f z ≠ h z :=
    (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (x:=(f y,h y)) ne |>
      (cf.prodMk_nhds ch).eventually
  apply mem_closure_iff_frequently.mp (regular_dense y)
  filter_upwards [hf,hh,no] with z h₁ h₂ hn
  exact fun hz => hn ((h₁.2 hz).trans (h₂.2 hz).symm)

theorem potential_global {a : RealCovector} (ha : SmoothCovector a) (hc : ClosedCovector a) :
    ∃ f, ∀ y, PotentialAt a f y := by
  obtain ⟨g,hg⟩ := regular_potential ha hc
  choose h hh using potential_near ha hc hg
  let f (y) := h y y
  have germ (y) : f =ᶠ[𝓝 y] h y := by
    filter_upwards [eventually_eventually_nhds.mpr (hh y)] with z hz
    exact localPotential_unique (f:=h z) (h:=h y) (hh z) hz
  refine ⟨f,?_⟩
  intro y F
  apply ((hh y).self_of_nhds.1 F).congr_of_eventuallyEq
  have e : f =ᶠ[𝓝 (F.chart.symm F.parameter.val)] h y := by rw [frame_inverse_parameter]; exact germ y
  exact e.comp_tendsto (F.chart.symm.continuousAt (frame_parameter_mem_target F)).tendsto

theorem potential_smooth {a : RealCovector} (ha : SmoothCovector a)
    {f : Resolved → ℝ} (hf : ∀ y, PotentialAt a f y) : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f := by
  intro y
  obtain ⟨F⟩ := surfaceFrame_nonempty y
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  have hd (x) (hx : x ∈ F.index.domain) : HasFDerivAt (inCoordinates F f)
      (covChart a F.index x) x := hf _ (F.index.atParam ⟨x,hx⟩)
  have sm : ContDiffOn ℝ ∞ (inCoordinates F f) F.index.domain := by
    apply (contDiffOn_infty_iff_fderiv_of_isOpen F.index.domain_open).mpr
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,?_⟩
    have ca : ContDiffOn ℝ ∞ (covChart a F.index) F.index.domain :=
      fun x hx => (ha (F.index.atParam ⟨x,hx⟩)).contDiffWithinAt
    exact ca.congr fun x hx => (hd x hx).fderiv
  have atChart : ContDiffAt ℝ ∞ (inCoordinates F f) (F.chart y) := by
    rw [F.value]
    exact sm.contDiffAt (F.index.domain_open.mem_nhds F.parameter.property)
  have chartS := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)
  apply (atChart.contMDiffAt.comp y chartS).congr_of_eventuallyEq
  filter_upwards [F.chart.open_source.mem_nhds F.in_source] with z hz
  simp only [inCoordinates,comp_apply,F.chart.left_inv hz]

theorem closed_covector_exact {a : RealCovector} (ha : SmoothCovector a) (hc : ClosedCovector a) :
    ∃ f : Resolved → ℝ, ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f ∧
      ∀ {y : Resolved} (F : SurfaceFrame y), fderiv ℝ (inCoordinates F f) F.parameter.val =
        covChart a F.index F.parameter.val := by
  obtain ⟨f,hf⟩ := potential_global ha hc
  exact ⟨f,potential_smooth ha hf,fun F => (hf _ F).fderiv⟩

end Ricci5.Kummer.Forms.IndependentMarking
