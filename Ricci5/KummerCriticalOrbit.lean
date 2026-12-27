import Ricci5.KummerCriticalRemainder

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A uniform small-scale test for all finite iterates up to a first exit. -/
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

open RealGeometry.GaugeWeight (radiusAt radius_lower)


variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
  {R K J ν : ℝ} {T : SmoothPotentialTriple → SmoothPotentialTriple}

def CriticalOscillation (M : IndependentMarking) (T : SmoothPotentialTriple → SmoothPotentialTriple)
    (a K ν : ℝ) : Prop :=
  ∀ n : ℕ, (∀ k ≤ n, M.WeightedEnergyBall a K (T^[k] originTriple)) →
    let β := T^[n+1] originTriple
    ∀ y, ∃ U : Set Resolved, MeasurableSet U ∧ ν*(radiusAt a y)^4 ≤ flatMeasure.real U ∧
      ∀ z ∈ U, (radiusAt a y)^4 * |criticalWeight a y*M.negativeTotal β y -
        criticalWeight a z*M.negativeTotal β z| ≤ (K*errorSize a)^2/4

theorem critical_orbit (h : M.Realizes p s) (hr : 0 < R)
    (step : ∀ α β, M.WeightedEnergyBall (R^8) K α → M.WeightedEnergyBall (R^8) K β →
      M.energyGap (T β) (T α) ≤ 4*(K*gain (R^8))^2 * M.energyGap β α)
    (prop : ∀ α, M.WeightedEnergyBall (R^8) K α → M.NegativeBudget (R^8) K (T α) →
      M.WeightedEnergyBall (R^8) K (T α))
    (bd : M.criticalNegative (R^8) (T originTriple) ≤ J*(errorSize (R^8))^2)
    (large : 2*J+1 < ν*K^2/4) (small : 8*K^4*R^(13/2:ℝ) ≤ 1)
    (osc : M.CriticalOscillation T (R^8) K ν) :
    ∀ n : ℕ, M.WeightedEnergyBall (R^8) K (T^[n] originTriple) ∧
      M.NegativeBudget (R^8) K (T^[n+1] originTriple) := by
  have ap := pow_pos hr 8
  have ep : 0 < errorSize (R^8) := Real.rpow_pos_of_pos ap _
  have neg (n : ℕ) (prev : ∀ k ≤ n, M.WeightedEnergyBall (R^8) K (T^[k] originTriple)) :
      M.NegativeBudget (R^8) K (T^[n+1] originTriple) := by
    have spread : M.NegativeSpread (R^8) K ν (T^[n+1] originTriple) := by
      intro y bad
      obtain ⟨U,meas,size,localBd⟩ := osc n prev y
      refine ⟨U,meas,size,?_⟩
      intro z hz
      have t := (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity :
        (0:ℝ) ≤ (radiusAt (R^8) y)^4)).trans (localBd z hz)
      rw [← criticalWeight_scale ap y] at bad
      linarith only [bad,t]
    apply spread.budget h ap
    rw [iterate_succ_apply']
    linarith only [critical_transfer h hr step (prev n le_rfl),bd,
      mul_lt_mul_of_pos_right large (pow_pos ep 2),mul_le_mul_of_nonneg_right small (sq_nonneg (errorSize (R^8)))]
  have stay (n : ℕ) : ∀ k ≤ n, M.WeightedEnergyBall (R^8) K (T^[k] originTriple) := by
    induction n with
    | zero =>
      intro k hk
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact M.origin_ball h _ _
    | succ n ih =>
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl|lt
      · have z := neg n ih
        rw [iterate_succ_apply'] at z ⊢
        exact prop _ (ih n le_rfl) z
      · exact ih k (by omega)
  exact fun n => ⟨stay n n le_rfl,neg n (stay n)⟩

theorem critical_threshold {J ν : ℝ} (hj : 0 ≤ J) (hv : 0 < ν) :
    ∃ H : ℝ, 0 < H ∧ ∀ K ≥ H, 2*J+1 < ν*K^2/4 ∧
      ∃ t : ℝ, 0 < t ∧ ∀ R ∈ Ioo (0:ℝ) t, 8*K^4*R^(13/2:ℝ) ≤ 1 := by
  let w := 4*(2*J+1)/ν
  have wp : 0 < w := by unfold w; positivity
  refine ⟨Real.sqrt w + 1,by positivity,?_⟩
  intro K hk
  have kp := (by positivity : 0 < Real.sqrt w + 1).trans_le hk
  constructor
  · have e : w < K^2 := by
      nlinarith only [Real.sq_sqrt wp.le,Real.sqrt_nonneg w,
        pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ Real.sqrt w + 1) hk 2]
    unfold w at e
    have z := (div_lt_iff₀ hv).mp e
    linarith only [z]
  refine ⟨min 1 (1/(8*K^4)),lt_min one_pos (by positivity),?_⟩
  intro R hR
  obtain ⟨ru,rl⟩ := lt_min_iff.mp hR.2
  have t := Real.rpow_le_rpow_of_exponent_ge hR.1 ru.le (by norm_num : (1:ℝ) ≤ 13/2)
  rw [Real.rpow_one] at t
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < 8*K^4)).mp (t.trans rl.le)

end Ricci5.Kummer.Forms.IndependentMarking
