import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitCoreModel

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
local instance instCoreRadiusTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open Hopf
attribute [local instance] ScaleChart.inst
variable {d D : ℝ}

def modelZone (b : Tip) (a N : ℝ) : Set Resolved :=
  {y | ∃ (j : Bool) (p : affineDomain), chartParam b j p = y ∧ radiusSq p.val ≤ (N*a)^2}

theorem ScaleChart.near_origin (z : ScaleChart d D) {b : Tip} {N : ℝ}
    (hy : z.y ∈ modelZone b z.a N) (small : (N*z.a)^2 < (3*coreRadius/4)^2)
    (size : 2*(1+N^2)*z.a < d) :
    (∃ j, z.i = .cap b j) ∧ 2*radiusAt z.a z.y ^ 2 < d*z.a := by
  obtain ⟨j,p,e,h⟩ := hy
  have zone : z.y ∈ capZone := by
    rw [←e]
    apply mem_iUnion.mpr
    refine ⟨b,?_⟩
    obtain ⟨u,v⟩ := cap_radius_data b j p
    change radius b _ < _ ∧ denominator b _ < _
    rw [u,v]
    refine ⟨?_, h.trans_lt small⟩
    have hm := (line_mass j p.val).trans_lt (h.trans_lt small)
    rw [show 3*gateRadius/4 = gateRadius*(3/4) by ring]
    apply wrap_bound_part
    rw [show coreRadius*(3/4) = 3*coreRadius/4 by ring]
    have hp : 0 < 3*coreRadius/4 := by have := coreRadius_pos; positivity
    apply (pi_norm_lt_iff hp).mpr
    intro i
    simpa only [Real.norm_eq_abs,abs_of_pos hp] using
      sq_lt_sq.mp ((Hopf.component_le_mass _ i).trans_lt hm)
  constructor
  · have u : radius b (blowdown z.y) < gateRadius := by
      rw [←e];exact (param_mem b j p).1
    clear e h small size
    rcases z with ⟨M,P,σ,A,hm,det,hn,a,ha,strip,y,i,inst,o,l,t,eq,rp,tp,dom,geom⟩
    change y ∈ capZone at zone
    change radius b (blowdown y) < gateRadius at u
    change ∃ j, i = .cap b j
    cases i with
    | window w => exact (geom.1 zone).elim
    | cap c k =>
      obtain ⟨_,_,hs,_,_⟩ := geom
      let q : affineDomain := ⟨o,hs.trans core_three_quarters⟩
      have f : chartParam c k q = y :=
        ((ChartIndex.cap c k).chart_symm_param q).symm.trans eq
      have v : radius c (blowdown y) < gateRadius := by rw [←f];exact (param_mem c k q).1
      have ne : c = b := by
        by_contra hc
        exact disjoint_left.mp (quotient_balls_disjoint hc)
          ((mem_tipBall_iff c _).mpr (v.trans (by core_bound)))
          ((mem_tipBall_iff b _).mpr (u.trans (by core_bound)))
      subst c
      exact ⟨k,rfl⟩
  have l := (cap_radius_bounds z.ha b j p).2.2
  rw [e] at l
  calc
    _ ≤ 2*(z.a^2+(N*z.a)^2) := by linarith only [l,h]
    _ = 2*(1+N^2)*z.a*z.a := by ring
    _ < _ := mul_lt_mul_of_pos_right size z.ha

theorem ScaleChart.in_core_of_small (z : ScaleChart d D) {b : Tip} {j : Bool}
    (eq : z.i = .cap b j) (hs : (z.M.tip b).scale.S < modeShell)
    (size : 2*radiusAt z.a z.y ^ 2 < d*z.a) : z.InCore b j := by
  refine ⟨eq,hs,?_⟩
  intro x hx
  have sp := (z.M.tip b).scale.hS
  have sl : (z.M.tip b).scale.S ≤ 1 := hs.le.trans (by unfold modeShell; nlinarith only [core_sq_le])
  have lo : d*z.a ≤ (z.M.tip b).scale.S :=
    (z.strip b).1.trans (((z.h b).2.2.1.symm.le).trans (pow_le_of_le_one sp.le sl (by decide)))
  apply lt_of_le_of_lt _ (size.trans_le lo)
  rcases z with ⟨M,P,σ,A,hm,det,hn,a,ha,strip,y,i,inst,o,l,t,e,rp,tp,dom,geom⟩
  change i = _ at eq
  subst i
  obtain ⟨_,ho,hq,rr,tt⟩ := geom
  let q : affineDomain := ⟨o,hq.trans core_three_quarters⟩
  have f : chartParam b j q = y :=
    ((ChartIndex.cap b j).chart_symm_param q).symm.trans e
  have r := cap_zoom_radius ha b j q ho (θ:=1/64) ⟨by norm_num,le_rfl⟩
    (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx))
  have lq := (cap_radius_bounds ha b j q).1
  change radiusSq (zoom o l t x) ≤ 2*radiusAt a y ^ 2
  rw [rr,tt,←f]
  dsimp only at r lq
  change radiusSq (zoom q.val _ _ x) ≤ _
  linarith only [r,lq,sq_nonneg (radiusAt a (chartParam b j q))]

end Ricci5.Kummer.Forms.IndependentMarking
