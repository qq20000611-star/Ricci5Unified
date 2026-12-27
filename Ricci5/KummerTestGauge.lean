import Ricci5.KummerMixedInverse
import Ricci5.KummerGaugeApproximation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2 for a one-form satisfying the physical source profile and the
scaled chart tests. The estimate at the smaller Hölder exponent is
uniform as the background shrinks. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric
open Schauder.SecondOrder GaugeWeight

theorem GaugeWeight.test_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ (P : BackgroundScale), P.a ≤ 1 →
      ∀ {ν β A : ℝ} {f : OneForm}, ν < 2 → 0 ≤ A →
      (∀ y, Physical.length P.energy f y ≤ A * profile P.a (radiusAt P.a y)) →
      SourceCharts P ν β f (A * P.a^(ν+1)) →
      TestBound P ν β (M * (A * P.a^(ν+1))) f := by
  obtain ⟨R,hR,up⟩ := radius_upper
  let M := 1 + R^(7/4 : ℝ)
  have hm : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨M,one_pos.trans_le hm,?_⟩
  intro P hp ν β A f hi hA val charts
  have nn := mul_nonneg hA (Real.rpow_nonneg P.ha.le (ν+1))
  have inc := le_mul_of_one_le_left nn hm
  refine ⟨nn.trans inc,?_,ForcingBound.mono charts inc⟩
  intro y
  have hs := P.ha.trans_le (radius_lower P.ha y)
  change (fourth P.a y)^((ν+2)/4) * Physical.length P.energy f y ≤ _
  rw [← radius_pow P.ha]
  apply (mul_le_mul_of_nonneg_left (val y) (Real.rpow_nonneg hs.le (ν+2))).trans
  rw [mul_left_comm,mul_left_comm M]
  exact mul_le_mul_of_nonneg_left
    (profile_bound P.ha hp (radius_lower P.ha y) (up P.ha hp y) hi) hA

/-- Both systems of charts determine the same unique classical solution.
The weighted supremum and the physical second-order estimate have the
common amplitude factor A a^(ν+1). Only the β derivative bound K depends
on the individual background. -/
theorem cut_test_gauge {ν α β : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hab : α < β) (hb : β < 1) :
    ∃ ε δ η C D L : ℝ, 0 < ε ∧ 0 < δ ∧ 0 < η ∧ 0 < C ∧ 0 < D ∧ 0 < L ∧
      ∀ P : BackgroundScale, SmallScale P ε →
      ∃ (p q : Resolved → SchauderPatch) (K : ℝ), 0 < K ∧
      ∀ {A : ℝ} {f : OneForm}, 0 ≤ A →
        (∀ y, Physical.length P.energy f y ≤ A * profile P.a (radiusAt P.a y)) →
        SourceCharts P ν β f (A * P.a^(ν+1)) →
        ∃ u : OneForm,
          BallSolution P p ν α δ (C * (A * P.a^(ν+1))) (D * (A * P.a^(ν+1))) u f ∧
          BallSolution P q ν β η (C * (A * P.a^(ν+1))) (K * (A * P.a^(ν+1))) u f ∧
          (∀ v, ChartSolution P p ν δ v f ↔ v = u) ∧
          (∀ v, ChartSolution P q ν η v f ↔ v = u) ∧
          (∀ y, Physical.length P.energy u y ≤ C * (A * P.a^(ν+1)) / (radiusAt P.a y)^ν) ∧
          ∀ y r, r < δ → OnBall ((p y).unweighted P u) (p y).center r α
            (L * (A * P.a^(ν+1)) / (radiusAt P.a y)^ν) := by
  obtain ⟨ε,δ,η,C,D,he,hd,ht,hc,hD,H⟩ := cut_mixed_inverse lo hi ha hab hb
  obtain ⟨k,hk,up⟩ := SchauderPatch.uniform_scale hd
  obtain ⟨M,hm,test⟩ := GaugeWeight.test_bound
  refine ⟨min ε 1,δ,η,C*M,D*M,k^ν*(D*M),lt_min he one_pos,hd,ht,
    mul_pos hc hm,mul_pos hD hm,by positivity,?_⟩
  intro P small
  have hp := (lt_min_iff.mp small.1).2.le
  obtain ⟨p,q,K,hK,solve⟩ := H P ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  refine ⟨p,q,K*M,mul_pos hK hm,?_⟩
  intro A f hA val charts
  obtain ⟨u,h,g,hu,hv⟩ := solve (test P hp hi hA val charts)
  rw [← mul_assoc C M,← mul_assoc D M] at h
  rw [← mul_assoc C M,← mul_assoc K M] at g
  refine ⟨u,h,g,hu,hv,fun y => ?_,fun y r hr => ?_⟩
  · apply (le_div_iff₀ (Real.rpow_pos_of_pos (P.ha.trans_le (radius_lower P.ha y)) ν)).mpr
    rw [mul_comm (Physical.length _ _ _),radius_pow P.ha]
    exact h.sup y
  · rw [mul_assoc (k^ν) (D*M)]
    have nn := mul_nonneg hA (Real.rpow_nonneg P.ha.le (ν+1))
    exact h.physical lo (mul_nonneg (mul_pos hD hm).le nn) hk y (up P hp y _ (h.valid y)) hr

end Ricci5.Kummer.RealGeometry
