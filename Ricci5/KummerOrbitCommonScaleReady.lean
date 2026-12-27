import Ricci5.KummerOrbitCommonScaleLow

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
local instance instCommonScaleReadyTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {e : ScaleParameters} {R c C θ : ℝ} {p : Labels} {P : BackgroundScale}
  {σ : Tip → Bool} {M : Labels → IndependentMarking} {T : CorrectionMap}

def ScaleSites (c C R θ : ℝ) (P : BackgroundScale) : Prop :=
  ∀ y, ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C),
    z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y ∧ z.width θ

theorem NaturalScaleData.ready (h : NaturalScaleData e R p P σ M T)
    (hc : 0 < c) (band : ∀ b, magnitude (p b) ∈ Icc c C)
    {u} (hu : u ∈ e.domain c) (rp : 0 < R)
    (cfg : JetConstants) (hm : cfg.m = relativeFloor c) (hD : cfg.D = shiftFactor c C)
    (small : R^8 ≤ coreRadius ∧ R^8 ≤ relativeFloor c)
    (tiny : cfg.B * gain (R^8) ≤ cfg.ε) (bp : 0 ≤ cfg.B)
    (low : ∀ {H τ J B F W Y N} (z : ScaleChart cfg.m cfg.D),
      z.M.NaturalSolution P σ p u R e.K e.L H τ J B e.Z F W Y N (T u) →
      z.a = R^8 → z.width cfg.θ →
      SpatialBound (solutionField T u z.site) (cfg.B * z.weight))
    (z : ScaleChart (relativeFloor c) (shiftFactor c C)) (za : z.a = R^8)
    (atP : z.M.atlas = P) (wide : z.width cfg.θ) :
    ∃ b : ScaleChart cfg.m cfg.D, JetReady cfg M (scaleNormalizer R p) T u R b ∧
      b.site = z.site ∧ b.y = z.y ∧ b.weight = z.weight := by
  obtain ⟨ud,uc⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hu)
  have dp := e.dp
  obtain ⟨_,_,_,_,_,_,_,_,sol⟩ := h.sol u (mem_ball_zero_iff.mpr (by linarith))
  have held := sol
  obtain ⟨_,re,det,hn,_⟩ := sol
  have st := relative_scale_band hc rp band uc.le re
  have eq := atP.trans (h.atlas u).symm
  let v := z.reframe eq re det hn (by rw [za]; exact st)
  suffices ∀ v : ScaleChart (relativeFloor c) (shiftFactor c C),
      v.M = M u → v.A = scaleNormalizer R p u → v.a = R^8 → v.width cfg.θ →
      ∃ b : ScaleChart cfg.m cfg.D, JetReady cfg M (scaleNormalizer R p) T u R b ∧
        b.site = v.site ∧ b.y = v.y ∧ b.weight = v.weight from this v rfl rfl za wide
  rw [← hm,← hD]
  intro b em ea er w
  have act := b.common em h.atlas (closedBall 0 (e.d/4))
  have reg (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (solutionField T u b.site) x := by
    have a := (h.smooth b.site act).1.contDiffAt ((spatialDomain_open _).mem_nhds
      (show (u,x) ∈ spatialDomain (e.d/4/2) from ⟨mem_ball_zero_iff.mpr (by linarith),hx⟩))
    exact a.comp (f:=fun y => (u,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  have bd := low b (by rw [em]; exact held) er w
  refine ⟨b,⟨em,ea,er,?_,w,?_,reg,fun x hx => bd.four (mul_nonneg bp b.weight_pos.le) hx⟩,
    rfl,rfl,rfl⟩
  · unfold ScaleChart.small
    rw [er,hm]
    exact small
  · exact (mul_le_mul_of_nonneg_left b.weight_gain bp).trans (by rw [er];exact tiny)

end Ricci5.Kummer.Forms.IndependentMarking
