import Ricci5.KummerChartGauge
import Ricci5.KummerAreaHolder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Normalized size of the covector and the radial metric derivative
on the actual truncated family. Both fit the same first-order weight. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

theorem chartGauge_bound {ν α δ : ℝ} (lo : 0 < ν) (hd : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      P.a ≤ 1 → (∀ y, (p y).valid P y δ) → ∀ {C : ℝ} (w : WeightedC2 P p ν α δ),
      ‖w‖ ≤ C * P.a^(ν+1) → ∀ y s, s < δ →
      OnBall (chartGauge w y) (p y).center s α (M*C*(P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨K,hk,scale⟩ := SchauderPatch.uniform_scale hd
  refine ⟨K^(ν+1),Real.rpow_pos_of_pos hk _,?_⟩
  intro P p hp v C w bound y s hs
  have h := w.norm_le_iff.mp bound
  have ht := (v y).scale_pos
  have hr := P.ha.trans_le (radius_lower P.ha y)
  have pow := Real.rpow_le_rpow hr.le (scale P hp y _ (v y)) (show 0 ≤ ν+1 by positivity)
  rw [Real.mul_rpow hk.le ht.le] at pow
  apply ((h.localBound y s hs).smul ((p y).scale P ^ (ν+1))⁻¹).mono (Set.Subset.refl _)
  rw [abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos ht _)),← div_eq_inv_mul,
    Real.div_rpow P.ha.le hr.le,← mul_div_assoc,div_le_div_iff₀
      (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hr _)]
  exact (mul_le_mul_of_nonneg_left pow h.nonneg).trans_eq (by ring)

theorem area_rate_holder {ν α δ : ℝ} (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {P : BackgroundScale} {A : SchauderPatch} {y : Resolved},
      SmallScale P r → A.valid P y δ → ∀ b ∈ ball (1:ℝ) (1/2), ∀ i j,
      Box (closedBall A.center (δ/2)) (δ/2) α
        (fun x => areaRate P A b x i j) (C * (P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,hr,H⟩ := area_error_decay hd le
  obtain ⟨C,hc,D⟩ := H [none]
  refine ⟨min r capScaleThreshold,C,lt_min hr capScaleThreshold_pos,hc,?_⟩
  intro P A y small valid b hit i j
  have red {a : ℝ} (h : min r capScaleThreshold ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have low := radius_lower P.ha y
  have hp := P.ha.trans_le low
  have small4 : (P.a / radiusAt P.a y)^4 ≤ (P.a / radiusAt P.a y)^(ν+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos P.ha hp) ((div_le_one hp).mpr low)
      (by norm_num; linarith)
  apply ((D.holder hc hd le ha hb (red (min_le_left _ _)) valid hit (i,j)).mono
    (mul_le_mul_of_nonneg_left small4 hc.le)).of_eqOn
  intro x hx
  exact (area_mixed_hasDerivAt (red (min_le_right _ _)) valid le hit
    (closedBall_subset_ball (half_lt_self hd) hx) i j).deriv.symm

end Ricci5.Kummer.RealGeometry
