import Ricci5.KummerWeightedPositive

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Bounds without derivative hypotheses on the output, and the remaining
negative-component criterion for the orbit. -/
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


theorem origin_ball (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (a K : ℝ) : M.WeightedEnergyBall a K originTriple := by
  have z (i : Fin 3) (y) : M.exactEnergy (originTriple.val i) y = 0 := by
    have sm : SmoothCovector (0:RealCovector) := originTriple.property i
    have d : M.pairedDerivative 0 = 0 := by
      simpa using M.pairedDerivative_sub sm sm
    have eq : M.exactSquare 0 y = 0 :=
      congrArg (fun m : Mat => m i i) (M.origin_quadratic y)
    have po : M.positiveEnergy 0 y = 0 := by simp [positiveEnergy,d]
    change M.exactEnergy 0 y = 0
    unfold exactEnergy
    linarith only [M.energy_split h sm y,eq,po]
  intro y
  simp only [tripleEnergy,z,Finset.sum_const_zero,mul_zero]
  exact sq_nonneg _

theorem WeightedEnergyBall.integral_le {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    {a K : ℝ} {α : SmoothPotentialTriple} (w : M.WeightedEnergyBall a K α)
    (h : M.Realizes p s) (ha : 0 < a) :
    M.energyGap α originTriple ≤ (K*gain a)^2 := by
  have z := M.energyGap_integrable h α originTriple
  unfold energyGap
  rw [show originTriple.val = 0 from rfl,sub_zero] at z ⊢
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono z (integrable_const _) (w.uniform h ha)

theorem gain_fourth_le {R : ℝ} (hr : R ∈ Ioc (0:ℝ) 1) :
    gain (R^8)^4 ≤ R^60 := by
  have g : gain (R^8)^4 = R^77 := by
    rw [gain,←Real.rpow_natCast_mul hr.1.le,←Real.rpow_mul_natCast hr.1.le]
    norm_num
  rw [g]
  exact pow_le_pow_of_le_one hr.1.le hr.2 (by decide)

theorem output_energy_at_scale (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {T : SmoothPotentialTriple → SmoothPotentialTriple} {R K L : ℝ}
    (hr : R ∈ Ioc (0:ℝ) 1)
    (step : ∀ α β, M.WeightedEnergyBall (R^8) K α → M.WeightedEnergyBall (R^8) K β →
      M.energyGap (T β) (T α) ≤ 4*(K*gain (R^8))^2 * M.energyGap β α)
    (base : M.energyGap (T originTriple) originTriple ≤ L*R^60)
    {α : SmoothPotentialTriple} (w : M.WeightedEnergyBall (R^8) K α) :
    M.energyGap (T α) originTriple ≤ (8*K^4 + 2*L)*R^60 := by
  have c := step originTriple α (M.origin_ball h _ _) w
  have b := c.trans (mul_le_mul_of_nonneg_left
    (w.integral_le h (pow_pos hr.1 _)) (by positivity))
  apply (M.energyGap_triangle h (T α) (T originTriple) originTriple).trans
  linarith only [b,base,mul_le_mul_of_nonneg_left (gain_fourth_le hr) (by positivity : 0 ≤ K^4)]

theorem orbit_ball_of_negative (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {T : SmoothPotentialTriple → SmoothPotentialTriple} {a K : ℝ}
    (propagate : ∀ α, M.WeightedEnergyBall a K α → M.NegativeBudget a K (T α) →
      M.WeightedEnergyBall a K (T α))
    (neg : ∀ n : ℕ, M.NegativeBudget a K (T^[n+1] originTriple)) :
    ∀ n : ℕ, M.WeightedEnergyBall a K (T^[n] originTriple) := by
  intro n
  induction n with
  | zero => exact M.origin_ball h _ _
  | succ n ih =>
    rw [iterate_succ_apply']
    have e := neg n
    rw [iterate_succ_apply'] at e
    exact propagate _ ih e


end Ricci5.Kummer.Forms.IndependentMarking
