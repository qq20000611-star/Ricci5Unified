import Ricci5.KummerPeriodRaiseCoeff
import Ricci5.KummerOnBallSum
import Ricci5.KummerIteratedApply
import Ricci5.KummerLocalGaugeJet
import Ricci5.KummerAreaHorizontal
import Ricci5.KummerChartGaugeBound
import Ricci5.KummerPeriodScaled

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The weighted estimate for all parameter derivatives of a
covector passes to the raised field. The factor of one inverse
chart scale reflects the physical length of a coordinate vector. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


set_option maxHeartbeats 2800000 in
theorem period_shift_bound {ν α δ : ℝ} (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) (C : ℕ → ℝ) :
    ∃ (r ρ : ℝ) (D : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < D n) ∧
    ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {U : Set ℝ} {w : ℝ → WeightedC2 P p ν α δ},
      SmallScale P r → (∀ y, (p y).valid P y δ) → IsOpen U →
      ContDiffOn ℝ (⊤ : ℕ∞) w U → ∀ u ∈ U, u ∈ ball (0:ℝ) ρ →
      (∀ n, ‖iteratedDeriv n w u‖ ≤ C n * P.a^(ν+1)) →
      ∀ n y s, 0 < s → s < δ →
        OnBall (fun x => iteratedDeriv n
          (fun t => areaShift (areaCoordinate t) (w t) y x) u)
          (p y).center s α (D n * (P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,ρ,M,hr,hρ,_,act⟩ := period_raise_bound ha hb hd le
  obtain ⟨K,_,read⟩ := chartGauge_bound lo hd
  let B := fun n => K*C n
  refine ⟨min r 1,ρ,adjustedCost M B,lt_min hr one_pos,hρ,adjustedCost_pos M B,?_⟩
  intro P p U w sm valid hU hw u hu hit est n y s hs sub
  have sc : SmallScale P r :=
    ⟨sm.1.trans_le (min_le_left _ _),sm.2.1.trans_le (min_le_left _ _),
      sm.2.2.trans_le (min_le_left _ _)⟩
  obtain ⟨df,ac⟩ := act sc valid u hit y
  let z := (P.a / radiusAt P.a y)^(ν+1)
  have hz : 0 ≤ z :=
    Real.rpow_nonneg (div_nonneg P.ha.le (P.ha.trans_le (radius_lower P.ha y)).le) _
  let H (i : ℕ) (x : E) := (n.choose i : ℝ) •
    (iteratedDeriv i (periodRaise P p y x) u) (chartGauge (iteratedDeriv (n-i) w u) y x)
  have bounds (i : ℕ) : OnBall (H i) (p y).center s α
      ((n.choose i : ℝ) * M i * B (n-i) * z) := by
    have b := read (sm.1.le.trans (min_le_right _ _)) valid _ (est (n-i)) y s sub
    have c := (ac i hs sub b).smul (n.choose i)
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at c
    simpa only [H,B,z,mul_assoc] using c
  have h := OnBall.sum (Finset.range (n+1)) (fun i _ => bounds i)
  rw [← Finset.sum_mul] at h
  have major : scalarProductCost M B n ≤ adjustedCost M B n :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  apply (h.mono (Subset.refl _) (mul_le_mul_of_nonneg_right major hz)).of_germs
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball sub hx)] with a ha'
  have d : ContDiffAt ℝ (⊤ : ℕ∞) (fun b => chartGauge (w b) y a) u :=
    (chartGaugeCLM P (p:=p) ν α y ha').contDiff.contDiffAt.comp u
      (hw.contDiffAt (hU.mem_nhds hu))
  change iteratedDeriv n (fun b => periodRaise P p y a b (chartGauge (w b) y a)) u = _
  rw [iterated_apply_sum (df a ha') d n]
  exact Finset.sum_congr rfl fun i _ => by rw [chartGauge_iterated hU hw _ hu y ha']

end Ricci5.Kummer.RealGeometry
