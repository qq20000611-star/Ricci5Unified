import Ricci5.AdaptedGeometry
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! Joint time-space continuity in a fixed chart. Spatial derivatives are
computed on the open chart target, even at the initial time. -/

noncomputable section
open Matrix Filter Set Topology
open scoped ContDiff
namespace Ricci5
open LocalMetric

def spatialPartial (f : ℝ × Space5 → ℝ) (i : Index5) (p : ℝ × Space5) : ℝ :=
  partialDeriv (fun y => f (p.1,y)) i p.2

theorem spatialPartial_contDiffOn {f : ℝ × Space5 → ℝ} {U : Set Space5} (hU : IsOpen U)
    {T : ℝ} {m n : ℕ} (hm : m+1 ≤ n) (hf : ContDiffOn ℝ n f (Ico 0 T ×ˢ U)) (i : Index5) :
    ContDiffOn ℝ m (spatialPartial f i) (Ico 0 T ×ˢ U) := by
  let S := Ico 0 T ×ˢ U
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T).prod hU.uniqueDiffOn
  have hd := hf.fderivWithin (m := (m : WithTop ℕ∞)) hs (by exact_mod_cast hm)
  apply (hd.clm_apply (contDiffOn_const (c := ((0:ℝ), (Pi.single i 1 : Space5))))).congr
  intro p hp
  have he := (hf.differentiableOn (by exact_mod_cast (show n ≠ 0 by omega)) p hp).hasFDerivWithinAt
  have hslice := hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2
  have hmap : MapsTo (fun y : Space5 => (p.1,y)) U (Ico 0 T ×ˢ U) := fun _ hy => ⟨hp.1,hy⟩
  have hc := (he.comp p.2 hslice.hasFDerivWithinAt hmap).hasFDerivAt (hU.mem_nhds hp.2)
  exact congrArg (fun L : Space5 →L[ℝ] ℝ => L (Pi.single i 1)) hc.fderiv

namespace MetricTwoJetLimit
variable {ι : Type*} {L : Filter ι} {x : ι → Space5} {p : Space5}
    {A : ι → Space5 → MetricMatrix} {B : Space5 → MetricMatrix}
    (J : MetricTwoJetLimit L x p A B) (hn : (B p).det ≠ 0)
include J hn

set_option maxRecDepth 4096 in
theorem tensorNorm (n : ℕ) {a : ι → (Fin n → Index5) → ℝ} {b : (Fin n → Index5) → ℝ}
    (ha : ∀ I, Tendsto (fun u => a u I) L (𝓝 (b I))) :
    Tendsto (fun u => covariantNorm n (A u (x u)) (a u)) L (𝓝 (covariantNorm n (B p) b)) := by
  unfold covariantNorm
  apply Real.continuous_sqrt.continuousAt.tendsto.comp
  apply tendsto_finset_sum
  intro I _
  apply tendsto_finset_sum
  intro K _
  exact ((tendsto_finset_prod Finset.univ (fun k _ =>
    (FirstJetLimit.inv_entry J.entries hn (I k) (K k)).value)).mul (ha I)).mul (ha K)

set_option maxRecDepth 4096 in
theorem riemannNorm :
    Tendsto (fun u => LocalMetric.riemannNorm (A u) (x u)) L (𝓝 (LocalMetric.riemannNorm B p)) :=
  J.tensorNorm hn 4 fun I => tendsto_finset_sum Finset.univ (fun l _ =>
    (J.entries (I 0) l).value.mul (J.riemann hn l (I 1) (I 2) (I 3)))

set_option maxRecDepth 4096 in
theorem ricci (k j : Index5) :
    Tendsto (fun u => LocalMetric.ricci (A u) (x u) k j) L (𝓝 (LocalMetric.ricci B p k j)) :=
  tendsto_finset_sum Finset.univ (fun i _ => J.riemann hn i k i j)

set_option maxRecDepth 4096 in
theorem ricciNorm :
    Tendsto (fun u => LocalMetric.ricciNorm (A u) (x u)) L (𝓝 (LocalMetric.ricciNorm B p)) :=
  J.tensorNorm hn 2 fun I => J.ricci hn (I 0) (I 1)

set_option maxRecDepth 4096 in
theorem scalar :
    Tendsto (fun u => LocalMetric.scalar (A u) (x u)) L (𝓝 (LocalMetric.scalar B p)) :=
  tendsto_finset_sum Finset.univ fun i _ => tendsto_finset_sum Finset.univ fun j _ =>
    (FirstJetLimit.inv_entry J.entries hn i j).value.mul (J.ricci hn i j)

end MetricTwoJetLimit

namespace ChartRicciFlow
variable {X : Type*} [TopologicalSpace X] [ChartedSpace Space5 X] {T : ℝ}

theorem chart_twoJetLimit (g : ChartRicciFlow X T) (c : X) {p : ℝ × Space5}
    (hp : p ∈ Ico 0 T ×ˢ (chartAt Space5 c).target) :
    MetricTwoJetLimit (𝓝[Ico 0 T ×ˢ (chartAt Space5 c).target] p) Prod.snd p.2
      (fun u => g.metric c u.1) (g.metric c p.1) := by
  let S := Ico 0 T ×ˢ (chartAt Space5 c).target
  let f (i j : Index5) (u : ℝ × Space5) := g.metric c u.1 u.2 i j
  have hf (i j : Index5) : ContDiffOn ℝ 2 (f i j) S :=
    (g.smooth c i j).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd (k i j : Index5) : ContDiffOn ℝ 1 (spatialPartial (f i j) k) S :=
    spatialPartial_contDiffOn (chartAt Space5 c).open_target (n := 2) (by decide) (hf i j) k
  have hd₂ (l k i j : Index5) : ContDiffOn ℝ 0 (spatialPartial (spatialPartial (f i j) k) l) S :=
    spatialPartial_contDiffOn (chartAt Space5 c).open_target (n := 1) (by decide) (hd k i j) l
  have hr {u : ℝ × Space5} (hu : u ∈ S) := g.regular_spatial_chart c hu.1 hu.2
  constructor
  · intro i j
    refine ⟨(hf i j).continuousOn p hp, ?_, ((hr hp).smooth i j).differentiableAt (by norm_num), ?_⟩
    · filter_upwards [self_mem_nhdsWithin (a := p) (s := S)] with u hu
      exact ((hr hu).smooth i j).differentiableAt (by norm_num)
    · exact fun k => (hd k i j).continuousOn p hp
  · intro k i j
    refine ⟨(hd k i j).continuousOn p hp, ?_, SpatialJet.partial_differentiable ((hr hp).smooth i j) k, ?_⟩
    · filter_upwards [self_mem_nhdsWithin (a := p) (s := S)] with u hu
      exact SpatialJet.partial_differentiable ((hr hu).smooth i j) k
    · exact fun l => (hd₂ l k i j).continuousOn p hp

set_option maxRecDepth 4096 in
theorem continuousOn_chart_riemannNorm (g : ChartRicciFlow X T) (c : X) :
    ContinuousOn (fun p : ℝ × Space5 => LocalMetric.riemannNorm (g.metric c p.1) p.2)
      (Ico 0 T ×ˢ (chartAt Space5 c).target) := fun p hp =>
  (g.chart_twoJetLimit c hp).riemannNorm (g.positive c p.1 hp.1 p.2 hp.2).det_pos.ne'

set_option maxRecDepth 4096 in
theorem continuousOn_chart_ricciNorm (g : ChartRicciFlow X T) (c : X) :
    ContinuousOn (fun p : ℝ × Space5 => LocalMetric.ricciNorm (g.metric c p.1) p.2)
      (Ico 0 T ×ˢ (chartAt Space5 c).target) := fun p hp =>
  (g.chart_twoJetLimit c hp).ricciNorm (g.positive c p.1 hp.1 p.2 hp.2).det_pos.ne'

set_option maxRecDepth 4096 in
theorem continuousOn_chart_scalar (g : ChartRicciFlow X T) (c : X) :
    ContinuousOn (fun p : ℝ × Space5 => LocalMetric.scalar (g.metric c p.1) p.2)
      (Ico 0 T ×ˢ (chartAt Space5 c).target) := fun p hp =>
  (g.chart_twoJetLimit c hp).scalar (g.positive c p.1 hp.1 p.2 hp.2).det_pos.ne'

end ChartRicciFlow
end Ricci5
