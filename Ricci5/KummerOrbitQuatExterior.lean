import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitQuatSign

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem exterior_test_point :
    ∃ (w : Torus) (_ : Nonempty (ChartIndex.window w).domain)
      (p : (ChartIndex.window w).domain), (ChartIndex.window w).param p ∈ exterior fixedS := by
  let c : ℝ := (7*coreRadius/8)^2
  let p : affineDomain := ⟨(0,(c:ℂ)),by
    change ‖(c:ℂ)‖ * (1+Complex.normSq 0) < coreRadius^2
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold c; core_bound⟩
  let y := chartParam 0 false p
  have far : y ∉ capZone := by
    intro h
    obtain ⟨b,hb⟩ := mem_iUnion.mp h
    by_cases e : b = 0
    · subst b
      have d : denominator 0 (blowdown y) < (3*coreRadius/4)^2 := hb.2
      rw [(cap_radius_data 0 false p).2] at d
      change ‖(c:ℂ)‖ * (1+Complex.normSq 0) < _ at d
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at d
      norm_num [c] at d; nlinarith only [d,core_sq_pos]
    · exact disjoint_left.mp (quotient_balls_disjoint e)
        ((mem_tipBall_iff b (blowdown y)).mpr (hb.1.trans (by core_bound)))
        ((mem_tipBall_iff 0 _).mpr ((param_mem 0 false p).1.trans_le gate_le_quarter))
  obtain ⟨w,inst,hy⟩ := far_window far
  let i := ChartIndex.window w
  let q : i.domain := ⟨i.chart y,i.chart_target ▸ i.chart.map_source hy⟩
  refine ⟨w,inst,q,?_⟩
  rw [←i.chart_symm_param q]
  change i.chart.symm (i.chart y) ∈ exterior fixedS
  rw [i.chart.left_inv hy]
  exact far_active far

theorem window_limit_bound (N : IndependentMarking) :
    ∃ G : ℝ, 0 < G ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
      M.Realizes p s → M.densityClose →
      ∀ (w : Torus) [Nonempty (ChartIndex.window w).domain] (v : (ChartIndex.window w).domain),
      (ChartIndex.window w).param v ∈ exterior fixedS →
      ∀ {a K : ℝ} {u : ℕ → SmoothPotentialTriple}, 0 < a →
      (∀ n, M.WeightedEnergyBall a K (u n)) → FrameConverges u ((ChartIndex.window w).atParam v) →
      ‖orbitLimit u ((ChartIndex.window w).atParam v)‖^2 ≤ G * (K*gain a)^2 := by
  let J : Set RowJetData := {(N.localRows (.window 0) 0,0)}
  have kn : ∀ z ∈ J, negativeKernel z.1 := by
    intro z hz
    obtain rfl := mem_singleton_iff.mp hz
    exact N.localRows_kernel _ _
  obtain ⟨G,gp,amp⟩ := scaled_control isCompact_singleton kn
  refine ⟨G,gp,?_⟩
  intro M p s h det w inst v hv a K u ha stay conv
  let i := ChartIndex.window w
  have hx : (0:C2) ∈ M.zoomDomain i v.val 1 1 := by
    change zoom v.val 1 1 0 ∈ i.chart.target ∧ i.chart.symm (zoom v.val 1 1 0) ∈ i.active M.atlas.S
    rw [zoom,map_zero,add_zero,i.chart_symm_param v,i.chart_target]
    exact ⟨v.property,fixed_active M hv⟩
  have jet : rowJet (M.scaledRows i v.val 1 1) 0 ∈ J :=
    mem_singleton_iff.mpr (flat_row_jet M N w v.val 0 one_pos)
  apply le_of_tendsto (conv.limit.norm.pow 2)
  filter_upwards with n
  have bd := (amp M h det i v.val one_pos one_pos 0 hx jet (u n)).trans
    (mul_le_mul_of_nonneg_left ((stay n).uniform h ha _) gp.le)
  have eq : chartTriple i v.val 1 1 (u n) 0 = frameExact (u n) (i.atParam v) := by
    funext j
    rw [chartTriple,scaledExact,liftTwo_same one_pos,zoom,map_zero,add_zero]
    rfl
  rw [eq] at bd
  exact bd

end Ricci5.Kummer.Forms.IndependentMarking
