import Ricci5.KummerFirstPatchTest

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The nonlinear remainder needs oscillation control only up to a possible first exit. -/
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
    {T : SmoothPotentialTriple → SmoothPotentialTriple} {R K L ν : ℝ}

def OrbitOscillation (M : IndependentMarking) (T : SmoothPotentialTriple → SmoothPotentialTriple)
    (R K ν : ℝ) : Prop :=
  ∀ n : ℕ, (∀ k < 1+n, M.WeightedEnergyBall (R^8) K (T^[k] originTriple)) →
    M.GapOscillation (R^8) ν (K^2/64) (T^[1+n] originTriple) (T originTriple)

theorem first_exit_excluded (h : M.Realizes p s) (det : M.densityClose)
    (hr : 0 < R) (hl : 0 ≤ L)
    (step : ∀ α β, M.WeightedEnergyBall (R^8) K α → M.WeightedEnergyBall (R^8) K β →
      M.energyGap (T β) (T α) ≤ 4*(K*gain (R^8))^2 * M.energyGap β α)
    (small : 4*(K*gain (R^8))^2 ≤ 1/4)
    (base : M.energyGap (T originTriple) originTriple ≤ L*R^60)
    (pos : ∀ y, (physicalWeight (R^8) y)^2 * M.positiveTotal (T originTriple) y ≤
      9/128*(K*errorSize (R^8))^2)
    (prop : ∀ α, M.WeightedEnergyBall (R^8) K α → M.NegativeBudget (R^8) K (T α) →
      M.WeightedEnergyBall (R^8) K (T α))
    (enough : 16*K^2*L*R^28 < ν*(K^2/64))
    (test : M.FirstPatchTest R K L (T originTriple)) (osc : M.OrbitOscillation T R K ν) :
    ∀ n : ℕ, M.WeightedEnergyBall (R^8) K (T^[n] originTriple) ∧
      M.NegativeBudget (R^8) K (T^[n+1] originTriple) := by
  have first := test.bound h hr hl base pos
  have nextNeg (n : ℕ) (prev : ∀ k < 1+n, M.WeightedEnergyBall (R^8) K (T^[k] originTriple)) :
      M.NegativeBudget (R^8) K (T^[n+1] originTriple) := by
    have scale := M.orbit_scale_gap h det hr hl step small base 0 n prev
    simp only [Nat.zero_add,pow_zero,one_mul,iterate_one] at scale
    have e := scale.pointwise h (pow_pos hr 8) (by positivity) enough (osc n prev)
    rw [Nat.add_comm n 1]
    intro y
    have b := e y
    unfold gapDensity at b
    linarith only [first y,b,mul_le_mul_of_nonneg_left
      (M.negativeTotal_le_gap h (T^[1+n] originTriple) (T originTriple) y)
      (sq_nonneg (physicalWeight (R^8) y)),sq_nonneg (K*errorSize (R^8))]
  have stay (n : ℕ) : ∀ k ≤ n, M.WeightedEnergyBall (R^8) K (T^[k] originTriple) := by
    induction n with
    | zero =>
      intro k hk
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact M.origin_ball h _ _
    | succ n ih =>
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl|lt
      · have neg := nextNeg n (fun j hj => ih j (by omega))
        rw [iterate_succ_apply'] at neg ⊢
        exact prop _ (ih n le_rfl) neg
      · exact ih k (by omega)
  exact fun n => ⟨stay n n le_rfl,nextNeg n (fun k _ => stay k k le_rfl)⟩

end Ricci5.Kummer.Forms.IndependentMarking
