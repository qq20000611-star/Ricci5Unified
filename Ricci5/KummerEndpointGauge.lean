import Ricci5.KummerEndpointInverse
import Ricci5.KummerTestGauge

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Physical form of the estimate for a general, possibly nonsmooth
source with a geometric Hölder bound of the very same exponent. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric
open Schauder.SecondOrder
open GaugeWeight

theorem cut_uniform_test_gauge {ν β : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < β) (hb : β < 1) :
    ∃ ε δ C D L : ℝ, 0 < ε ∧ 0 < δ ∧ 0 < C ∧ 0 < D ∧ 0 < L ∧
      ∀ P : BackgroundScale, SmallScale P ε →
      ∃ p : Resolved → SchauderPatch, ∀ {A : ℝ} {f : OneForm}, 0 ≤ A →
        (∀ y, Physical.length P.energy f y ≤ A * profile P.a (radiusAt P.a y)) →
        SourceCharts P ν β f (A * P.a^(ν+1)) →
        ∃ u : OneForm,
          BallSolution P p ν β δ (C * (A * P.a^(ν+1))) (D * (A * P.a^(ν+1))) u f ∧
          (∀ v, ChartSolution P p ν δ v f ↔ v = u) ∧
          (∀ y, Physical.length P.energy u y ≤ C * (A * P.a^(ν+1)) / (radiusAt P.a y)^ν) ∧
          ∀ y r, r < δ → OnBall ((p y).unweighted P u) (p y).center r β
            (L * (A * P.a^(ν+1)) / (radiusAt P.a y)^ν) := by
  obtain ⟨ε,δ,C,D,he,hd,_,hc,hD,H⟩ := cut_uniform_test_inverse lo hi ha hb
  obtain ⟨k,hk,up⟩ := SchauderPatch.uniform_scale hd
  obtain ⟨M,hm,test⟩ := GaugeWeight.test_bound
  refine ⟨min ε 1,δ,C*M,D*M,k^ν*(D*M),lt_min he one_pos,hd,
    mul_pos hc hm,mul_pos hD hm,by positivity,?_⟩
  intro P small
  have hp := (lt_min_iff.mp small.1).2.le
  obtain ⟨p,solve⟩ := H P ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  refine ⟨p,?_⟩
  intro A f hA val charts
  obtain ⟨u,h,hu⟩ := solve (test P hp hi hA val charts)
  rw [← mul_assoc C M,← mul_assoc D M] at h
  refine ⟨u,h,hu,fun y => ?_,fun y r hr => ?_⟩
  · apply (le_div_iff₀ (Real.rpow_pos_of_pos (P.ha.trans_le (radius_lower P.ha y)) ν)).mpr
    rw [mul_comm (Physical.length _ _ _),radius_pow P.ha]
    exact h.sup y
  · rw [mul_assoc (k^ν) (D*M)]
    have nn := mul_nonneg hA (Real.rpow_nonneg P.ha.le (ν+1))
    exact h.physical lo (mul_nonneg (mul_pos hD hm).le nn) hk y (up P hp y _ (h.valid y)) hr

end Ricci5.Kummer.RealGeometry
