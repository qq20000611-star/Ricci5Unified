import Ricci5.NormNaturality
import Ricci5.RicciChange
import Ricci5.AtlasChange
import Ricci5.ChartContinuity
import Ricci5.Extension

/-! Gluing the coordinate curvature norm on a smooth atlas, including at the
initial time. A candidate extension therefore satisfies the required
spacetime continuity on each closed slab inside its lifetime. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace Ricci5
open LocalMetric
variable {X : Type*} [TopologicalSpace X] [ChartedSpace Space5 X] [IsManifold 𝓘(ℝ, Space5) ∞ X]
variable {T : ℝ}

theorem ChartRicciFlow.riemannNorm_eq_chart (g : ChartRicciFlow X T) {t : ℝ} (ht : t ∈ Ico 0 T)
    (c : X) {y : X} (hy : y ∈ (chartAt Space5 c).source) :
    g.riemannNorm t y = LocalMetric.riemannNorm (g.metric c t) (chartAt Space5 c y) := by
  have he := (g.metricChange ht y c (mem_chart_source Space5 y) hy).riemannNorm
  simpa only [ChartRicciFlow.riemannNorm, chartChange, (chartAt Space5 y).left_inv (mem_chart_source Space5 y)] using he

theorem ChartRicciFlow.ricciNorm_eq_chart (g : ChartRicciFlow X T) {t : ℝ} (ht : t ∈ Ico 0 T)
    (c : X) {y : X} (hy : y ∈ (chartAt Space5 c).source) :
    g.ricciNorm t y = LocalMetric.ricciNorm (g.metric c t) (chartAt Space5 c y) := by
  have he := (g.metricChange ht y c (mem_chart_source Space5 y) hy).ricciNorm
  simpa only [ChartRicciFlow.ricciNorm, chartChange, (chartAt Space5 y).left_inv (mem_chart_source Space5 y)] using he

theorem ChartRicciFlow.scalar_eq_chart (g : ChartRicciFlow X T) {t : ℝ} (ht : t ∈ Ico 0 T)
    (c : X) {y : X} (hy : y ∈ (chartAt Space5 c).source) :
    g.scalar t y = LocalMetric.scalar (g.metric c t) (chartAt Space5 c y) := by
  have he := (g.metricChange ht y c (mem_chart_source Space5 y) hy).scalar
  simpa only [ChartRicciFlow.scalar, chartChange, (chartAt Space5 y).left_inv (mem_chart_source Space5 y)] using he

omit [IsManifold 𝓘(ℝ, Space5) ∞ X] in
private theorem continuousOn_of_charts {q : ℝ → X → ℝ} (R : X → ℝ → Space5 → ℝ)
    (hR : ∀ c, ContinuousOn (fun u : ℝ × Space5 => R c u.1 u.2) (Ico 0 T ×ˢ (chartAt Space5 c).target))
    (hm : ∀ t ∈ Ico 0 T, ∀ c y, y ∈ (chartAt Space5 c).source → q t y = R c t (chartAt Space5 c y)) :
    ContinuousOn (fun u : ℝ × X => q u.1 u.2) (Ico 0 T ×ˢ univ) := by
  intro p hp
  let P := chartAt Space5 p.2
  let V := Ico 0 T ×ˢ P.source
  let f (u : ℝ × X) := (u.1,P u.2)
  have hmap : MapsTo f V (Ico 0 T ×ˢ P.target) := fun _ hu => ⟨hu.1,P.map_source hu.2⟩
  have hf : ContinuousOn f V := continuousOn_fst.prodMk
    (P.continuousOn.comp continuousOn_snd (fun _ hu => hu.2))
  have hv : ContinuousOn (fun u : ℝ × X => q u.1 u.2) V :=
    ((hR p.2).comp hf hmap).congr (fun u hu => hm u.1 hu.1 p.2 u.2 hu.2)
  have hc := mem_chart_source Space5 p.2
  apply (hv p ⟨hp.1,hc⟩).mono_of_mem_nhdsWithin
  have hnear : univ ×ˢ P.source ∈ 𝓝 p :=
    (isOpen_univ.prod P.open_source).mem_nhds ⟨mem_univ _,hc⟩
  filter_upwards [self_mem_nhdsWithin (a := p) (s := Ico 0 T ×ˢ (univ : Set X)),
    mem_nhdsWithin_of_mem_nhds hnear] with u hu hx
  exact ⟨hu.1,hx.2⟩

theorem ChartRicciFlow.continuousOn_riemannNorm (g : ChartRicciFlow X T) :
    ContinuousOn (fun u : ℝ × X => g.riemannNorm u.1 u.2) (Ico 0 T ×ˢ univ) :=
  continuousOn_of_charts (fun c t => LocalMetric.riemannNorm (g.metric c t)) g.continuousOn_chart_riemannNorm
    (fun _ ht c _ hy => g.riemannNorm_eq_chart ht c hy)

theorem ChartRicciFlow.continuousOn_ricciNorm (g : ChartRicciFlow X T) :
    ContinuousOn (fun u : ℝ × X => g.ricciNorm u.1 u.2) (Ico 0 T ×ˢ univ) :=
  continuousOn_of_charts (fun c t => LocalMetric.ricciNorm (g.metric c t)) g.continuousOn_chart_ricciNorm
    (fun _ ht c _ hy => g.ricciNorm_eq_chart ht c hy)

theorem ChartRicciFlow.continuousOn_scalar (g : ChartRicciFlow X T) :
    ContinuousOn (fun u : ℝ × X => g.scalar u.1 u.2) (Ico 0 T ×ˢ univ) :=
  continuousOn_of_charts (fun c t => LocalMetric.scalar (g.metric c t)) g.continuousOn_chart_scalar
    (fun _ ht c _ hy => g.scalar_eq_chart ht c hy)

omit [IsManifold 𝓘(ℝ, Space5) ∞ X] [ChartedSpace Space5 X] in
private theorem continuous_time_slice {q : ℝ → X → ℝ}
    (hq : ContinuousOn (fun u : ℝ × X => q u.1 u.2) (Ico 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ico 0 T) : Continuous (q t) := by
  rw [← continuousOn_univ]
  have hmap : MapsTo (fun y : X => (t,y)) univ (Ico 0 T ×ˢ univ) := fun _ _ => ⟨ht,mem_univ _⟩
  exact hq.comp (continuous_const.prodMk continuous_id).continuousOn hmap

theorem ChartRicciFlow.continuous_riemannNorm_slice (g : ChartRicciFlow X T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Continuous (g.riemannNorm t) := continuous_time_slice (q := g.riemannNorm) g.continuousOn_riemannNorm ht

theorem ChartRicciFlow.continuous_ricciNorm_slice (g : ChartRicciFlow X T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Continuous (g.ricciNorm t) := continuous_time_slice (q := g.ricciNorm) g.continuousOn_ricciNorm ht

theorem ChartRicciFlow.continuous_scalar_slice (g : ChartRicciFlow X T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Continuous (g.scalar t) := continuous_time_slice (q := g.scalar) g.continuousOn_scalar ht

theorem ChartRicciFlow.continuousOn_riemannNorm_slab {T' : ℝ} (e : ChartRicciFlow X T') (h : T < T') :
    ContinuousOn (fun u : ℝ × X => e.riemannNorm u.1 u.2) (Icc 0 T ×ˢ univ) :=
  e.continuousOn_riemannNorm.mono (fun _ hu => ⟨⟨hu.1.1,hu.1.2.trans_lt h⟩,hu.2⟩)

theorem CurvatureConclusion.no_metric_extension {g : ChartRicciFlow X T} {B : ℝ} (hc : CurvatureConclusion g B) :
    ¬ ∃ T' : ℝ, T < T' ∧ ∃ e : ChartRicciFlow X T',
      ∀ t ∈ Ico 0 T, ∀ p, EqOn (e.metric p t) (g.metric p t) (chartAt Space5 p).target := by
  rintro ⟨T',h,e,he⟩
  exact no_metric_extension_with_continuous_curvature hc ⟨T',h,e,he,e.continuousOn_riemannNorm_slab h⟩

theorem CurvatureConclusion.finite_maximal {g : ChartRicciFlow X T} {B : ℝ}
    (hc : CurvatureConclusion g B) (hT : 0 < T) : FiniteMaximalBoundedScalarOn X :=
  ⟨T, hT, g, ⟨B, hc.scalar_bound⟩, hc.peak_blowup, hc.no_metric_extension⟩

end Ricci5
