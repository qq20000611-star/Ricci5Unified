import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitComparisonDecay
import Ricci5.KummerWindowRadius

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
local instance instSiteRadiusTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open Hopf
open private window_weight_near from Ricci5.KummerWindowRadius
attribute [local instance] ScaleChart.inst

theorem cap_center_lower {a : ℝ} (ha : 0 < a) (b : Tip) (s : Bool) (p q : affineDomain)
    (hp : ‖p.val.1‖ ≤ 1) {x : C2} (hx : x ∈ modeBall)
    (eq : q.val = zoom p.val (1/64) (1/64 * radiusAt a (chartParam b s p)^2) x) :
    radiusAt a (chartParam b s p)^4 ≤ 16 * radiusAt a (chartParam b s q)^4 := by
  let R := radiusAt a (chartParam b s p)
  let S := radiusAt a (chartParam b s q)
  have x2 : ‖x.2‖ ≤ 2 :=
    (norm_snd_le x).trans ((mem_ball_zero_iff.mp hx).le.trans (by norm_num))
  have k : CapMetric.weight p.val.1 ≤ 2 := by
    rw [CapMetric.weight,Complex.normSq_eq_norm_sq]
    linarith only [pow_le_one₀ (norm_nonneg _) hp (n:=2)]
  have l : ‖p.val.2‖ ≤ ‖q.val.2‖ + R^2/32 := by
    have m := norm_sub_le (q.val.2) ((1/64 * R^2) • x.2)
    rw [show q.val.2 = p.val.2 + (1/64 * R^2) • x.2 by rw [eq]; rfl,add_sub_cancel_right,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at m
    rw [←show q.val.2 = p.val.2 + (1/64 * R^2) • x.2 by rw [eq];rfl] at m
    linarith only [m,mul_le_mul_of_nonneg_left x2 (sq_nonneg R)]
  have u : R^2 ≤ a^2 + radiusSq p.val := (cap_radius_bounds ha b s p).2.2
  have v : ‖q.val.2‖ ≤ S^2 := (cap_radius_bounds ha b s q).2.1
  have w : a^2 ≤ S^2 := pow_le_pow_left₀ ha.le (radius_lower ha _) 2
  have le : R^2 ≤ 4 * S^2 := by
    unfold radiusSq at u
    linarith only [u,v,w,l,mul_le_mul_of_nonneg_left k (norm_nonneg p.val.2),sq_nonneg S]
  exact (show R^4 = (R^2)^2 by ring).le.trans
    ((pow_le_pow_left₀ (sq_nonneg _) le 2).trans_eq (by unfold S;ring))

theorem window_width_bound {w : Torus} {o : C2} {r : ℝ}
    (dom : ∀ x ∈ closedBall (0:C2) 2, zoom o r r x ∈ windowDomain w) :
    r ≤ shapeBound * regularRadius w := by
  have le (z : ℂ) (hz : ‖z‖ ≤ 2) : |(o.1 + r • z).re| ≤ shapeBound * regularRadius w := by
    let x : C2 := (z,0)
    have hx : x ∈ closedBall (0:C2) 2 := mem_closedBall_zero_iff.mpr (by
      simpa [x,Prod.norm_def] using hz)
    let p := zoom o r r x
    have sm : ‖toBasis (pair p.1 p.2)‖ < regularRadius w := dom x hx
    have inv := basis_inv_bound (toBasis (pair p.1 p.2))
    rw [toBasis.symm_apply_apply] at inv
    exact (norm_le_pi_norm (pair p.1 p.2) 0).trans
      (inv.trans (mul_le_mul_of_nonneg_left sm.le shape_pos.le))
  have a := (abs_le.mp (le 1 (by norm_num))).2
  have c := (abs_le.mp (le (-1) (by norm_num))).1
  simp at a c
  linarith

theorem window_radius_lower :
    ∃ L : ℝ, 0 < L ∧ ∀ {a : ℝ}, 0 < a → a ≤ 1 → ∀ w (q : windowDomain w),
      (shapeBound * regularRadius w) ^ 4 ≤ L * radiusAt a (windowParam w q)^4 := by
  obtain ⟨l,_,lp,_,lower⟩ := outer_fourth_bounds zero_lt_one
  have sp := pow_pos shape_pos 4
  refine ⟨shapeBound^4 * max (shapeBound^4) l⁻¹,mul_pos sp (lt_max_of_lt_left sp),?_⟩
  intro a ap al w q
  let y := windowParam w q
  have eq : radiusAt a y ^ 4 = fourth a y := by
    rw [radiusAt,←Real.rpow_mul_natCast (fourth_pos ap _).le]
    norm_num
  rw [eq,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ sp.le
  by_cases h : ∃ b, radius b (blowdown y) ≤ gateRadius
  · obtain ⟨b,hb⟩ := h
    have sq : (regularRadius w / shapeBound) ^ 2 ≤ base (blowdown y) :=
      window_weight_near (q:=q) hb
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (fourth_pos ap y).le)
    apply (div_le_iff₀' sp).mp
    rw [←div_pow, fourth, show (regularRadius w / shapeBound) ^ 4 =
      ((regularRadius w / shapeBound) ^ 2)^2 by ring]
    exact (pow_le_pow_left₀ (sq_nonneg _) sq 2).trans (le_add_of_nonneg_left (by positivity))
  have out : y ∈ exterior 1 := fun b hb => h ⟨b,hb.1.trans (by core_bound)⟩
  have wh : regularRadius w ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have wn : 0 ≤ regularRadius w := le_min (by norm_num) (by positivity)
  apply (pow_le_one₀ wn wh).trans
  exact (inv_mul_cancel₀ lp.ne').symm.le.trans
    (mul_le_mul (le_max_right _ _) (lower ap.le al _ out).1 lp.le (le_max_of_le_left sp.le))


theorem ScaleChart.radius_compare {d D θ : ℝ} (ht : 0 < θ) :
    ∃ L : ℝ, 0 < L ∧ ∀ z : ScaleChart d D, z.a ≤ 1 → z.width θ →
      ∀ x ∈ modeBall, radiusAt z.a z.y ^ 4 ≤ L * radiusAt z.a (z.site.point x)^4 := by
  obtain ⟨W,wp,win⟩ := window_radius_lower
  refine ⟨max 16 (W/θ^4),lt_max_of_lt_left (by norm_num),?_⟩
  rintro ⟨M,p,σ,A,h,det,hn,a,ha,strip,y,i,inst,o,r,t,eq,rp,tp,dom,geom⟩ al wide x hx
  change θ^4 * radiusAt a y^4 ≤ (r*t)^2 at wide
  change radiusAt a y^4 ≤ _ * radiusAt a (i.chart.symm (zoom o r t x))^4
  have sub : modeBall ⊆ closedBall (0:C2) 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have mem (v : C2) (hv : v ∈ closedBall (0:C2) 2) : zoom o r t v ∈ i.domain := by
    rw [←i.chart_target]
    exact (dom hv).1
  cases i with
  | window w =>
    obtain ⟨_,tr⟩ := geom
    subst t
    let q : windowDomain w := ⟨_,mem x (sub hx)⟩
    have e : (ChartIndex.window w).chart.symm (zoom o r r x) = windowParam w q :=
      (ChartIndex.window w).chart_symm_param q
    rw [e]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    rw [←sq,←pow_mul] at wide
    exact wide.trans ((pow_le_pow_left₀ rp.le (window_width_bound (w:=w) mem) 4).trans
      (win ha al w q))
  | cap b s =>
    obtain ⟨_,ho,hs,rr,tt⟩ := geom
    let u : affineDomain := ⟨o,hs.trans core_three_quarters⟩
    let v : affineDomain := ⟨_,mem x (sub hx)⟩
    have yz : chartParam b s u = y :=
      ((ChartIndex.cap b s).chart_symm_param u).symm.trans eq
    have e : (ChartIndex.cap b s).chart.symm (zoom o r t x) = chartParam b s v :=
      (ChartIndex.cap b s).chart_symm_param v
    rw [e,←yz]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    apply cap_center_lower ha b s u v ho hx
    rw [yz,←tt,←rr]

end Ricci5.Kummer.Forms.IndependentMarking
