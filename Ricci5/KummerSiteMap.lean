import Ricci5.KummerSiteInverse
import Ricci5.KummerRoughSite
import Ricci5.KummerComplexAtlas

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The transition through the specified point of two real parametrizations.
The map retains the actual atlas change on a neighbourhood, so that its
derivative can be used in the transformation of covectors. -/
open Filter Topology Function
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight Concentration Concentration.Physical EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice

theorem site_map {Q : BackgroundScale} {g h : R → Mat} {u v : OneForm → R → R} {x y : R}
    (s : RoughSite Q g u x) (t : RoughSite Q h v y)
    (p : s.index.domain) (q : t.index.domain)
    (hp : s.param x = p.val) (hq : t.param y = q.val)
    (eq : t.index.param q = s.index.param p) :
    ∃ F : R → R, F x = y ∧ ContDiffAt ℝ 3 F x ∧
      (∀ᶠ z in 𝓝 x, t.param (F z) =
        (@ChartIndex.chart _ t.index ⟨q⟩ ∘ (@ChartIndex.chart _ s.index ⟨p⟩).symm) (s.param z) ∧
        (@ChartIndex.chart _ s.index ⟨p⟩).symm (s.param z) ∈ (@ChartIndex.chart _ t.index ⟨q⟩).source) := by
  let _ : Nonempty s.index.domain := ⟨p⟩
  let _ : Nonempty t.index.domain := ⟨q⟩
  let H := t.index.chart ∘ s.index.chart.symm
  have hx : s.param x ∈ s.index.chart.target := by
    rw [hp, s.index.chart_target]
    exact p.property
  have overlap : s.index.chart.symm (s.param x) ∈ t.index.chart.source := by
    rw [hp, s.index.chart_symm_param p, ← eq]
    exact t.index.param_mem_source q
  have hit : H (s.param x) = t.param y := by
    unfold H
    rw [comp_apply, hp, s.index.chart_symm_param p, ← eq, t.index.chart_param, hq]
  have dh : ContDiffAt ℝ 3 H (s.param x) :=
    ((indexed_chart_change s.index t.index hx overlap).restrict_scalars ℝ).of_le le_top
  have ds : ContDiffAt ℝ 3 s.param x := s.smooth.self_of_nhds.of_le (by simp)
  have dhs := dh.comp x ds
  obtain ⟨G, inv, dg, back⟩ := site_inverse t.smooth.self_of_nhds t.bij
  have dg' : ContDiffAt ℝ 3 G ((H ∘ s.param) x) := by rw [comp_apply, hit]; exact dg
  refine ⟨G ∘ (H ∘ s.param), by rw [comp_apply, comp_apply, hit, inv], dg'.comp x dhs, ?_⟩
  have near : Tendsto (H ∘ s.param) (𝓝 x) (𝓝 (t.param y)) := by
    rw [← hit]
    exact dhs.continuousAt
  have c := (s.index.chart.symm.continuousAt hx).comp ds.continuousAt
  filter_upwards [near.eventually back, c.preimage_mem_nhds
    (t.index.chart.open_source.mem_nhds overlap)] with z hz inside
  exact ⟨hz,inside⟩

end Ricci5.Kummer.RealGeometry
