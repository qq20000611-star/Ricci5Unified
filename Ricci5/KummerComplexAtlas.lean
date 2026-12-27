import Ricci5.KummerRegularTransitions
import Ricci5.KummerCanonicalForm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The square Kummer resolution with its actual complex analytic atlas. The
regular overlap argument uses local lifts. At the exceptional spheres the other
coordinate is given by the transition of the line bundle of degree −2. -/
noncomputable section
open Set Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer
open CanonicalForm

theorem overlap_slope_ne_zero (b : Tip) {y : Resolved} (hn : y∈chartSet b false) (hs : y∈chartSet b true) :
    (coordinates b false y).1≠0 := by
  have e := (y.property b).1
  change Hopf.size (direction b y)=weight b (blowdown y)^2 at e
  have hw := cut_one hn.1.le
  change weight b (blowdown y)=1 at hw
  rw [hw,one_pow] at e
  have h := Hopf.overlap_slopes e hn.2.2.ne' (show 1-direction b y 0≠0 from hs.2.2.ne')
  change Hopf.slope (direction b y)≠0
  intro h0
  rw [h0,mul_zero] at h
  exact zero_ne_one h

theorem affineChange_twice {p : ComplexPlane} (hp : p.1≠0) : affineChange (affineChange p)=p := by
  apply Prod.ext
  · exact inv_inv _
  · change (p.1⁻¹)^2*(p.1^2*p.2)=p.2
    field_simp

theorem affineChange_analytic {p : ComplexPlane} (hp : p.1≠0) : ContDiffAt ℂ ⊤ affineChange p :=
  (contDiffAt_fst.inv hp).prodMk ((contDiffAt_fst.pow 2).mul contDiffAt_snd)

def capChange (s t : Bool) (p : ComplexPlane) := if s=t then p else affineChange p

theorem cap_coordinates_change (b : Tip) (s t : Bool) (y : Resolved)
    (hs : y∈chartSet b s) (ht : y∈chartSet b t) :
    coordinates b t y=capChange s t (coordinates b s y) ∧ ContDiffAt ℂ ⊤ (capChange s t) (coordinates b s y) := by
  cases s <;> cases t
  · exact ⟨rfl,contDiffAt_id⟩
  · exact ⟨chart_transition b y hs ht,affineChange_analytic (overlap_slope_ne_zero b hs ht)⟩
  · have h := chart_transition b y ht hs
    change coordinates b true y=affineChange (coordinates b false y) at h
    have hn := overlap_slope_ne_zero b ht hs
    change coordinates b false y=affineChange (coordinates b true y) ∧ ContDiffAt ℂ ⊤ affineChange (coordinates b true y)
    rw [h,affineChange_twice hn]
    exact ⟨rfl,affineChange_analytic (inv_ne_zero hn)⟩
  · exact ⟨rfl,contDiffAt_id⟩

namespace ChartIndex

theorem cap_at_source (b : Tip) (s : Bool) [Nonempty (cap b s).domain] {y : Resolved}
    (hy : y∈(cap b s).chart.source) :
    y∈chartSet b s ∧ (cap b s).chart y=coordinates b s y := by
  obtain ⟨p,rfl⟩ := (cap b s).source_rep hy
  exact ⟨param_mem b s p,((cap b s).chart_param p).trans (coordinates_param b s p).symm⟩

theorem cap_of_singular (i : ChartIndex) (p : i.domain) (hr : i.flat p ∉ regular) :
    ∃ b s, i=cap b s := by
  cases i with
  | window t => exact (hr (window_regular t p)).elim
  | cap b s => exact ⟨b,s,rfl⟩

end ChartIndex

theorem cap_chart_formula (b c : Tip) (s t : Bool) [Nonempty (ChartIndex.cap b s).domain]
    [Nonempty (ChartIndex.cap c t).domain] {x : ComplexPlane}
    (hx : x∈(ChartIndex.cap b s).chart.target)
    (hy : (ChartIndex.cap b s).chart.symm x∈(ChartIndex.cap c t).chart.source) :
    b=c ∧ ContDiffAt ℂ ⊤ (capChange s t) x ∧
      ((ChartIndex.cap c t).chart ∘ (ChartIndex.cap b s).chart.symm) =ᶠ[𝓝 x] capChange s t := by
  let e := (ChartIndex.cap b s).chart
  let y := e.symm x
  have hs := ChartIndex.cap_at_source b s (e.map_target hx)
  have ht := ChartIndex.cap_at_source c t hy
  have hbc : b=c := by
    by_contra h
    exact disjoint_left.mp (quotient_balls_disjoint h) ((mem_tipBall_iff b _).mpr (hs.1.1.trans_le gate_le_quarter))
      ((mem_tipBall_iff c _).mpr (ht.1.1.trans_le gate_le_quarter))
  subst c
  have hcoord : coordinates b s y=x := hs.2.symm.trans (e.right_inv hx)
  have han := (cap_coordinates_change b s t y hs.1 ht.1).2
  rw [hcoord] at han
  refine ⟨rfl,han,?_⟩
  have inside := (e.symm.continuousAt hx).eventually_mem ((ChartIndex.cap b t).chart.open_source.mem_nhds hy)
  filter_upwards [e.open_target.mem_nhds hx,inside] with u hu hv
  obtain ⟨hn,he⟩ := ChartIndex.cap_at_source b s (e.map_target hu)
  obtain ⟨hm,hf⟩ := ChartIndex.cap_at_source b t hv
  change (ChartIndex.cap b t).chart (e.symm u)=_
  rw [hf,(cap_coordinates_change b s t _ hn hm).1,←he,e.right_inv hu]

theorem cap_chart_change (b c : Tip) (s t : Bool) [Nonempty (ChartIndex.cap b s).domain]
    [Nonempty (ChartIndex.cap c t).domain] {x : ComplexPlane}
    (hx : x∈(ChartIndex.cap b s).chart.target)
    (hy : (ChartIndex.cap b s).chart.symm x∈(ChartIndex.cap c t).chart.source) :
    ContDiffAt ℂ ⊤ ((ChartIndex.cap c t).chart ∘ (ChartIndex.cap b s).chart.symm) x :=
  (cap_chart_formula b c s t hx hy).2.1.congr_of_eventuallyEq (cap_chart_formula b c s t hx hy).2.2

theorem indexed_chart_change (i j : ChartIndex) [Nonempty i.domain] [Nonempty j.domain] {x : ComplexPlane}
    (hx : x∈i.chart.target) (hy : i.chart.symm x∈j.chart.source) :
    ContDiffAt ℂ ⊤ (j.chart ∘ i.chart.symm) x := by
  let p : i.domain := ⟨x,i.chart_target ▸ hx⟩
  obtain ⟨q,hq⟩ := j.source_rep hy
  have he : i.param p=j.param q := (i.chart_symm_param p).symm.trans hq.symm
  by_cases hr : i.flat p∈regular
  · exact regular_chart_change i j p q he hr
  · have hf : i.flat p=j.flat q := by rw [←i.blowdown_param,←j.blowdown_param,he]
    obtain ⟨b,s,ei⟩ := i.cap_of_singular p hr
    obtain ⟨c,t,ej⟩ := j.cap_of_singular q (hf ▸ hr)
    subst i
    subst j
    exact cap_chart_change b c s t hx hy

theorem atlas_change_analytic {e f : OpenPartialHomeomorph Resolved ComplexPlane}
    (he : e∈atlas ComplexPlane Resolved) (hf : f∈atlas ComplexPlane Resolved) {x : ComplexPlane}
    (hx : x∈e.target) (hy : e.symm x∈f.source) : ContDiffAt ℂ ⊤ (f ∘ e.symm) x := by
  obtain ⟨i,hi,rfl⟩ := atlas_presentation he
  obtain ⟨j,hj,rfl⟩ := atlas_presentation hf
  letI := hi
  letI := hj
  exact indexed_chart_change i j hx hy

instance resolvedComplexManifold : IsManifold 𝓘(ℂ, ComplexPlane) ⊤ Resolved := by
  apply isManifold_of_contDiffOn
  intro e f he hf x hx
  have h : x∈(e.symm.trans f).source := hx.1
  exact (atlas_change_analytic he hf h.1 h.2).contDiffWithinAt

end Ricci5.Kummer
