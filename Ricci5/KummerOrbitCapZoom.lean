import Ricci5.KummerOrbitCapCenter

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


theorem cap_zoom_active (M : IndependentMarking) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) coreRadius)
    (b : Tip) (s : Bool) [Nonempty (ChartIndex.cap b s).domain]
    (p : affineDomain) (hs : radiusSq p.val < (3*coreRadius/4)^2)
    (hp : ‖p.val.1‖ ≤ 1) {θ : ℝ} (ht : θ ∈ Ioc (0:ℝ) (1/64)) :
    let i := ChartIndex.cap b s
    let ρ := radiusAt a (chartParam b s p)
    let t := θ*ρ^2
    closedBall (0:C2) 2 ⊆ M.zoomDomain i p.val θ t ∧
      ∀ x ∈ closedBall (0:C2) 2, criticalWeight a (chartParam b s p) ≤
        4 * criticalWeight a (i.chart.symm (zoom p.val θ t x)) := by
  intro i ρ t
  have rp : 0 < ρ := ha.1.trans_le (radius_lower ha.1 _)
  have ub : ρ^2 ≤ a^2 + radiusSq p.val := (cap_radius_bounds ha.1 b s p).2.2
  have dom (x : C2) (hx : x ∈ closedBall (0:C2) 2) :
      zoom p.val θ t x ∈ affineDomain := by
    change radiusSq (zoom p.val θ (θ*ρ^2) x) < coreRadius^2
    have le : radiusSq (zoom p.val θ (θ*ρ^2) x) ≤ 9/8*radiusSq p.val + 3/32*ρ^2 :=
      cap_zoom_radius ha.1 b s p hp ht hx
    have h2 : a^2 ≤ coreRadius^2 := pow_le_pow_left₀ ha.1.le ha.2 2
    nlinarith only [le,hs,ub,h2,core_sq_pos]
  constructor
  · intro x hx
    refine ⟨?_,mem_univ _⟩
    rw [i.chart_target]
    exact dom x hx
  intro x hx
  let q : affineDomain := ⟨_,dom x hx⟩
  have eq : i.chart.symm (zoom p.val θ t x) = chartParam b s q := i.chart_symm_param q
  rw [eq]
  let σ := radiusAt a (chartParam b s q)
  have sp : 0 < σ := ha.1.trans_le (radius_lower ha.1 _)
  have le : σ ≤ 2*ρ := by
    have e : radiusSq q.val ≤ 9/8*radiusSq p.val + 3/32*ρ^2 := cap_zoom_radius ha.1 b s p hp ht hx
    have c : σ^2 ≤ a^2 + radiusSq q.val := (cap_radius_bounds ha.1 b s q).2.2
    have d : radiusSq p.val ≤ ρ^2 := (cap_radius_bounds ha.1 b s p).1
    have l : a ≤ ρ := radius_lower ha.1 _
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [e,c,d,pow_le_pow_left₀ ha.1.le l 2,sq_nonneg ρ]
  change ρ^(-(3/2):ℝ) ≤ 4*σ^(-(3/2):ℝ)
  rw [Real.rpow_neg rp.le,Real.rpow_neg sp.le,←one_div,←div_eq_mul_inv,div_le_div_iff₀
    (Real.rpow_pos_of_pos rp _) (Real.rpow_pos_of_pos sp _),one_mul]
  refine (Real.rpow_le_rpow sp.le le (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
  rw [Real.mul_rpow (by norm_num) rp.le]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : (3/2:ℝ) ≤ 2)).trans (by norm_num)

end Ricci5.Kummer.Forms.IndependentMarking
