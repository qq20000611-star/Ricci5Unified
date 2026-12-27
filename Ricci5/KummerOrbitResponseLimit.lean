import Ricci5.KummerOrbitStrictLines

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instResponseLimitTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d a : ℝ}
  {Y : Labels → ChartField} {R : Labels → SourceField}


variable {b : ModeSite}

theorem ResponseLaw.uniform_limit (h : ResponseLaw M A T d Y R)
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (mix : MixedFamily M A T d) (hb : CommonSite M (closedBall 0 d) b)
    (ha : a < d/2) (p : Labels) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    TendstoUniformlyOn (fun t : ℝ => fun z : Labels × C2 => fieldSlope Y p t z.1 b z.2)
      (paramLine (chartView Y b) p) stepFilter (closedBall (0:Labels) a ×ˢ closedBall (0:C2) r) := by
  let _ := two_finite
  have q := h.uniform_cauchy data hd mix hb ha p hr
  apply q.tendstoUniformlyOn_of_tendsto
  intro z hz
  obtain ⟨D,t⟩ := CompleteSpace.complete (q.cauchy_map hz)
  have m : HasLineDerivAt ℝ (fun v => Y v b z.2) D z.1 p :=
    hasLineDerivAt_iff_tendsto_slope_zero.mpr t
  unfold paramLine chartView
  rw [m.lineDeriv]
  exact t

theorem smaller_box {z : Labels × C2} (hz : z ∈ spatialDomain d) :
    ∃ a < d, ∃ r ∈ Ioo (0:ℝ) (1/2),
      closedBall (0:Labels) a ×ˢ closedBall (0:C2) r ∈ 𝓝 z := by
  obtain ⟨a,hu,ha⟩ := exists_between (mem_ball.mp hz.1)
  obtain ⟨r,hx,hr⟩ := exists_between (show dist z.2 0 < 1/2 from mem_ball.mp hz.2)
  exact ⟨a,ha,r,⟨dist_nonneg.trans_lt hx,hr⟩,prod_mem_nhds
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hu)) ball_subset_closedBall)
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hx)) ball_subset_closedBall)⟩

theorem ResponseLaw.line_continuous (h : ResponseLaw M A T d Y R)
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (mix : MixedFamily M A T d) (hb : CommonSite M (closedBall 0 d) b) (p : Labels) :
    ContinuousOn (paramLine (chartView Y b) p) (spatialDomain (d/2)) := by
  intro z hz
  obtain ⟨a,ha,r,hr,m⟩ := smaller_box hz
  obtain ⟨a',lt,le⟩ := exists_between ha
  apply ContinuousAt.continuousWithinAt
  refine ((h.uniform_limit data hd mix hb ha p hr).continuousOn ?_).continuousAt m
  apply Eventually.frequently
  filter_upwards [slope_stays (p:=p) lt] with t ht
  have ct := (h.jets b hb).continuous
  have f : Continuous (fun y : Labels × C2 => (y.1+t • p,y.2)) := by fun_prop
  have i : closedBall (0:Labels) a ×ˢ closedBall (0:C2) r ⊆ spatialDomain (d/2) :=
    prod_mono (closedBall_subset_ball ha) (closedBall_subset_ball hr.2)
  exact ((ct.comp (f:=fun y : Labels × C2 => (y.1+t • p,y.2)) f.continuousOn
    (fun y hy => ⟨closedBall_subset_ball le (ht y.1 hy.1),(i hy).2⟩)).sub
    (ct.mono i)).const_smul t⁻¹

theorem ResponseLaw.cOne (h : ResponseLaw M A T d Y R)
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (mix : MixedFamily M A T d) (hb : CommonSite M (closedBall 0 d) b) :
    ContDiffOn ℝ 1 (chartView Y b) (spatialDomain (d/2)) := by
  have ct := h.line_continuous data hd mix hb
  refine joint_of_lines (h.jets b hb) ?_ ct
  intro z hz p
  obtain ⟨a,ha,r,hr,m⟩ := smaller_box hz
  have lim := h.uniform_limit data hd mix hb ha p hr
  let L := 𝓝 z.1 ×ˢ stepFilter
  have q : Tendsto (fun y : Labels × ℝ => (y.1,z.2)) L (𝓝 z) :=
    tendsto_fst.prodMk_nhds tendsto_const_nhds
  have t : Tendsto Prod.snd L stepFilter := tendsto_snd
  have e := ((ct p).continuousAt ((spatialDomain_open _).mem_nhds hz)).tendsto.comp q
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [q.eventually m,t.eventually (Metric.tendstoUniformlyOn_iff.mp lim _ (half_pos ep)),
    Metric.tendsto_nhds.mp e _ (half_pos ep)] with y hy hi hj
  exact lt_of_le_of_lt (dist_triangle _ (paramLine (chartView Y b) p (y.1,z.2)) _)
    ((add_lt_add ((dist_comm _ _).trans_lt (hi _ hy)) hj).trans_eq (add_halves ε))

end Ricci5.Kummer.Forms.IndependentMarking
