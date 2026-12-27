import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitCriticalChart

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
local instance instCriticalZoomTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

attribute [local instance] ScaleChart.inst
variable {d D : ℝ}

theorem exterior_critical_compare :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 0 < a → a ≤ coreRadius →
      ∀ y ∉ capZone, ∀ z, criticalWeight a y ≤ C * criticalWeight a z := by
  obtain ⟨l,_,lp,_,lo⟩ := outer_fourth_bounds (show 0 < fixedS by unfold fixedS; core_bound)
  obtain ⟨U,up,hi⟩ := RealGeometry.GaugeWeight.radius_upper
  let t := (-(3/2):ℝ)
  let L := l^(1/4:ℝ)
  have p : 0 < L := Real.rpow_pos_of_pos lp _
  have q : 0 < U^t := Real.rpow_pos_of_pos up _
  refine ⟨L^t/U^t,div_pos (Real.rpow_pos_of_pos p _) q,?_⟩
  intro a ap ac y hy z
  have au : a ≤ 1 := ac.trans core_le_one
  have lb : L ≤ radiusAt a y :=
    Real.rpow_le_rpow lp.le (lo ap.le au y (far_active hy)).1 (by norm_num)
  have ub : U^t ≤ criticalWeight a z := Real.rpow_le_rpow_of_nonpos
    (ap.trans_le (radius_lower ap z)) (hi ap au z) (by unfold t;norm_num)
  exact (Real.rpow_le_rpow_of_nonpos p lb (by norm_num : (-(3/2):ℝ) ≤ 0)).trans
    ((div_mul_cancel₀ (L^t) q.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left ub (div_pos (Real.rpow_pos_of_pos p _) q).le))

theorem ScaleChart.critical_compare :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ScaleChart d D, b.small → ∀ x ∈ modeBall,
      criticalWeight b.a b.y ≤ C * criticalWeight b.a (b.site.point x) := by
  obtain ⟨C,cp,far⟩ := exterior_critical_compare
  refine ⟨max 4 C,lt_max_of_lt_right cp,?_⟩
  rintro ⟨M,p,s,A,h,det,hn,a,ha,strip,y,i,inst,o,r,t,eq,rp,tp,dom,geom⟩ sm x hx
  have ac : a ≤ coreRadius := sm.1
  change criticalWeight a y ≤ max 4 C * criticalWeight a (i.chart.symm (zoom o r t x))
  cases i with
  | window w =>
    exact (far ha ac y geom.1 _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (criticalWeight_pos ha _).le)
  | cap b side =>
    obtain ⟨_,ho,hs,rr,tt⟩ := geom
    let q : affineDomain := ⟨o,hs.trans core_three_quarters⟩
    have yz : chartParam b side q = y :=
      ((ChartIndex.cap b side).chart_symm_param q).symm.trans eq
    have cmp := (M.cap_zoom_active ⟨ha,ac⟩ b side q hs ho (θ:=1/64)
      ⟨by norm_num,le_rfl⟩).2 x
      (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx))
    rw [yz] at cmp
    rw [rr,tt]
    exact cmp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (criticalWeight_pos ha _).le)


def ScaleChart.width (b : ScaleChart d D) (θ : ℝ) : Prop :=
  θ^4 * radiusAt b.a b.y ^ 4 ≤ (b.r*b.t)^2

theorem ScaleChart.critical_mass (hd : 0 < d) (D : ℝ) {θ : ℝ} (hp : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ScaleChart d D, b.small → b.width θ →
      ∀ v : OrbitSeq, RowBounded b.M v → ContinuousOn (b.site.correction v) modeBall →
      ∀ r ∈ Ioo (0:ℝ) (1/2),
      physicalWeight b.a b.y ^ 2 *
        (∫ x in closedBall (0:C2) r, ‖b.site.correction v x‖^2 ∂windowHaar) ≤
      C * ∫ y, criticalWeight b.a y * b.M.variationDensity v y ∂flatMeasure := by
  obtain ⟨G,gp,bd⟩ := variation_control hd D
  obtain ⟨L,lp,cmp⟩ := critical_compare (d:=d) (D:=D)
  refine ⟨2*(L*G)/θ^4,by positivity,?_⟩
  intro b sm wide v hv cv r hr
  let w := criticalWeight b.a
  let F := fun y => w y * b.M.variationDensity v y
  let K := closedBall (0:C2) r
  let f := fun x => ‖b.site.correction v x‖^2
  have sub : K ⊆ modeBall := closedBall_subset_ball hr.2
  have fi : IntegrableOn f K windowHaar :=
    ((cv.mono sub).norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have wc := criticalWeight_cont b.ha
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn wc.continuousOn
  have hi : Integrable F flatMeasure := (hv.integral b.h b.det).2.1.bdd_mul
    wc.aestronglyMeasurable (ae_of_all _ fun y => hA y (mem_univ y))
  have wp := criticalWeight_pos b.ha
  have nn (y) : 0 ≤ F y := mul_nonneg (wp y).le (hv.nonneg b.h y)
  have z := zoom_integral_le b.i b.o b.rp b.tp (isCompact_closedBall (0:C2) r)
    (fun _ hx => (b.active (sub hx)).1) (hi.const_mul (L*G))
    (fun y => mul_nonneg (by positivity) (nn y)) (fi.const_mul (w b.y)) (by
      intro x hx
      have m := sub hx
      change w b.y * f x ≤ L * G * (w (b.site.point x) * b.M.variationDensity v (b.site.point x))
      exact (mul_le_mul (cmp b sm x m) (bd b v hv.frames x m)
        (sq_nonneg _) (mul_pos lp (wp _)).le).trans_eq (by unfold w;ring))
  rw [integral_const_mul,integral_const_mul] at z
  have area : 1/2 ≤ 2 * Complex.normSq b.i.areaCoefficient := by
    cases b.i with
    | window _ => norm_num [ChartIndex.areaCoefficient]
    | cap _ s => cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
  have pos : 0 ≤ w b.y * ∫ x in K, f x ∂windowHaar :=
    mul_nonneg (wp _).le (integral_nonneg fun _ => sq_nonneg _)
  have le := (mul_le_mul area (mul_le_mul_of_nonneg_right wide pos)
    (mul_nonneg (by positivity) pos) (by linarith only [area])).trans z
  rw [←criticalWeight_scale b.ha,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < θ^4)]
  change (w b.y * radiusAt b.a b.y ^ 4) * (∫ x in K, f x ∂windowHaar) * θ^4 ≤
    2*(L*G) * ∫ y, F y ∂flatMeasure
  linarith only [le]

end Ricci5.Kummer.Forms.IndependentMarking
