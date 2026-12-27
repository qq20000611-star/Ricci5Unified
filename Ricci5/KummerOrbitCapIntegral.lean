import Ricci5.KummerOrbitCapZoom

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


def capIntegral (M : IndependentMarking) (a : ℝ) (b : Tip) (s : Bool)
    [Nonempty (ChartIndex.cap b s).domain] (p : affineDomain) (θ : ℝ) (v : SmoothPotentialTriple) :=
  let ρ := radiusAt a (chartParam b s p)
  ∫ x in closedBall (0:C2) 2, M.tripleEnergy v.val
    ((ChartIndex.cap b s).chart.symm (zoom p.val θ (θ*ρ^2) x)) ∂windowHaar

theorem cap_integral_bound (M : IndependentMarking) {l : Labels} {u : Tip → Bool}
    (h : M.Realizes l u) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) coreRadius)
    (b : Tip) (s : Bool) [Nonempty (ChartIndex.cap b s).domain]
    (p : affineDomain) (hs : radiusSq p.val < (3*coreRadius/4)^2)
    (hp : ‖p.val.1‖ ≤ 1) {θ : ℝ} (ht : θ ∈ Ioc (0:ℝ) (1/64)) (v : SmoothPotentialTriple) :
    θ^4 * physicalWeight a (chartParam b s p)^2 * M.capIntegral a b s p θ v ≤
      8 * M.criticalEnergy a v := by
  let i := ChartIndex.cap b s
  let y := chartParam b s p
  let ρ := radiusAt a y
  let t := θ*ρ^2
  let K := closedBall (0:C2) 2
  let D := fun x => M.tripleEnergy v.val (i.chart.symm (zoom p.val θ t x))
  have rp : 0 < ρ := ha.1.trans_le (radius_lower ha.1 y)
  have tp := mul_pos ht.1 (pow_pos rp 2)
  obtain ⟨sub,cmp⟩ := M.cap_zoom_active ha b s p hs hp ht
  have hk : IsCompact K := isCompact_closedBall _ _
  have di : IntegrableOn D K windowHaar := by
    apply ContinuousOn.integrableOn_compact hk
    intro x hx
    exact ((M.total_continuous h v).continuousAt.comp
      ((i.chart.continuousAt_symm (sub hx).1).comp
        (zoom_smooth p.val θ t).continuous.continuousAt)).continuousWithinAt
  have hi := ((criticalWeight_cont ha.1).mul (M.total_continuous h v)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ:=flatMeasure)
  have z := zoom_integral_le i p.val ht.1 tp hk (fun _ hx => (sub hx).1) (hi.const_mul 4)
    (fun w => mul_nonneg (by norm_num) (mul_nonneg (criticalWeight_pos ha.1 w).le
      (M.tripleEnergy_nonneg h _ w))) (di.const_mul (criticalWeight a y)) (by
      intro x hx
      change criticalWeight a y * D x ≤ 4 * (criticalWeight a _ * D x)
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (cmp x hx) (M.tripleEnergy_nonneg h _ _))
  have ac : 2 * Complex.normSq i.areaCoefficient = 1/2 := by
    unfold i
    cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
  rw [ac,integral_const_mul,integral_const_mul] at z
  change 1/2 * ((θ*t)^2 * (criticalWeight a y * M.capIntegral a b s p θ v)) ≤
    4*M.criticalEnergy a v at z
  rw [←criticalWeight_scale ha.1]
  change θ^4 * (criticalWeight a y * ρ^4) * _ ≤ _
  unfold t at z
  linarith only [z]

end Ricci5.Kummer.Forms.IndependentMarking
