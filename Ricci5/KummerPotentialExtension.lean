import Ricci5.KummerRegularPotential
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Match the potential on a punctured coordinate ball before extending
over an exceptional sphere. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open Metric

theorem normal_puncture {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball (0:ℂ) r ∩ {z | z ≠ 0}) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall (0:ℂ) r
  have src (z) : z ∈ e.source := by simp [e]
  have tgt : e.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  have orig : e 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have eq : e '' ({0} : Set ℂ)ᶜ = ball 0 r ∩ {z | z ≠ 0} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨tgt ▸ e.map_source (src x),fun h => hx (e.injOn (src _) (src _) (h.trans orig.symm))⟩
    · rintro ⟨hz,hn⟩
      have h : z ∈ e.target := tgt.symm ▸ hz
      refine ⟨e.symm z,?_,e.right_inv h⟩
      intro hx
      exact hn ((e.right_inv h).symm.trans ((congrArg e (show e.symm z = 0 from hx)).trans orig))
  have rk : 1 < Module.rank ℝ ℂ := by rw [←Module.finrank_eq_rank]; norm_num
  rw [←eq]
  exact (isConnected_compl_singleton_of_one_lt_rank rk (0:ℂ)).isPreconnected.image e
    (e.continuousOn.mono (fun _ _ => src _))

theorem punctured_cap_connected {x : C2} (hx : x.2 = 0) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball x r ∩ {z | z.2 ≠ 0}) := by
  have eq : ball x r ∩ {z | z.2 ≠ 0} =
      ball x.1 r ×ˢ (ball (0:ℂ) r ∩ {z | z ≠ 0}) := by
    ext z
    simp [Metric.mem_ball,Prod.dist_eq,max_lt_iff,hx,and_assoc]
  rw [eq]
  exact isPreconnected_ball.prod (normal_puncture hr)

def LocalPotential (a : RealCovector) (g h : Resolved → ℝ) (y : Resolved) :=
  PotentialAt a h y ∧ (blowdown y ∈ regular → h y = g y)

theorem potential_near {a : RealCovector} (ha : SmoothCovector a) (hc : ClosedCovector a)
    {g : Resolved → ℝ} (hg : ∀ y, blowdown y ∈ regular → PotentialAt a g y) (y : Resolved) :
    ∃ h, ∀ᶠ z in 𝓝 y, LocalPotential a g h z := by
  by_cases hr : blowdown y ∈ regular
  · refine ⟨g,?_⟩
    filter_upwards [(regular_open.preimage continuous_blowdown).mem_nhds hr] with z hz
    exact ⟨hg z hz,fun _ => rfl⟩
  obtain ⟨b,s,p,he⟩ : ∃ b s, y ∈ range (chartParam b s) := by
    rcases two_kinds_of_charts y with ⟨t,q,rfl⟩|h
    · exact (hr (window_regular t q)).elim
    · exact h
  let i := ChartIndex.cap b s
  let : Nonempty i.domain := ⟨p⟩
  let F : SurfaceFrame y := ⟨i,p,he⟩
  have hp : p.val.2 = 0 := by
    by_contra hn
    exact hr (he ▸ (regular_iff_normal_ne_zero b s p).mpr hn)
  obtain ⟨r,rp,sub⟩ := Metric.isOpen_iff.mp i.domain_open p.val p.property
  let B := ball p.val r
  let S := {z : C2 | z.2 ≠ 0}
  have os : IsOpen S := isOpen_ne_fun continuous_snd continuous_const
  have closed : ClosedOn (covChart a i) i.domain := by
    intro x hx
    let G := i.atParam ⟨x,hx⟩
    exact ⟨(ha G).differentiableAt (by simp),hc G⟩
  obtain ⟨u,hu⟩ := convex_primitive closed isOpen_ball (convex_ball _ _) sub
  have hg' : PrimitiveOn (covChart a i) (B ∩ S) (g ∘ i.chart.symm) := by
    intro z hz
    let q : i.domain := ⟨z,sub hz.1⟩
    exact hg (i.param q) ((regular_iff_normal_ne_zero b s q).mpr hz.2) (i.atParam q)
  obtain ⟨c,match'⟩ := primitive_match hg' hu ((isOpen_ball.inter os).inter isOpen_ball)
    (by rw [inter_assoc,inter_comm S B,←inter_assoc,inter_self]; exact punctured_cap_connected hp rp)
  let H := fun z => u (i.chart z) + c
  have here : i.chart y ∈ B := by
    rw [show i.chart y = p.val from F.value]
    exact mem_ball_self rp
  refine ⟨H,?_⟩
  filter_upwards [i.chart.open_source.mem_nhds F.in_source,
    (i.chart.continuousAt F.in_source).preimage_mem_nhds (isOpen_ball.mem_nhds here)] with z hz hb
  obtain ⟨q,hq⟩ := i.source_rep hz
  let G : SurfaceFrame z := ⟨i,q,hq⟩
  have hq' : i.chart z = q.val := G.value
  have h : q.val ∈ B := hq' ▸ (show i.chart z ∈ B from hb)
  constructor
  · apply potential_change G
    apply ((hu _ h).add_const c).congr_of_eventuallyEq
    filter_upwards [i.chart.open_target.mem_nhds (frame_parameter_mem_target G)] with x hx
    change u (i.chart (i.chart.symm x)) + c = _
    rw [i.chart.right_inv hx]
  · intro hz'
    have reg : blowdown (i.param q) ∈ regular := hq.symm ▸ hz'
    have hm := match' q.val ⟨⟨h,(regular_iff_normal_ne_zero b s q).mp reg⟩,h⟩
    rw [comp_apply,i.chart_symm_param,hq] at hm
    unfold H
    rw [hq',hm]

end Ricci5.Kummer.Forms.IndependentMarking
