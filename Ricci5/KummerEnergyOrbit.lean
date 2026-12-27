import Ricci5.KummerEnergyTriangle

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Uniform bounds for every finite segment staying in the derivative ball.
No membership is needed for the final output. -/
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


theorem energy_orbit_radius (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose)
    {T : SmoothPotentialTriple → SmoothPotentialTriple} {a K q : ℝ}
    (step : ∀ α β, M.WeightedEnergyBall a K α → M.WeightedEnergyBall a K β →
      M.energyGap (T β) (T α) ≤ q * M.energyGap β α) (hq : q ≤ 1/4)
    (α : SmoothPotentialTriple) (m : ℕ) (ball : ∀ k < m, M.WeightedEnergyBall a K (T^[k] α)) :
    M.energyGap (T^[m] α) α ≤ 4 * M.energyGap (T α) α := by
  induction m with
  | zero =>
    rw [iterate_zero_apply,M.energyGap_self h det]
    exact mul_nonneg (by norm_num) (M.energyGap_nonneg h _ _)
  | succ m ih =>
    have d := step α (T^[m] α) (ball 0 (Nat.zero_lt_succ m)) (ball m m.lt_succ_self)
    have prev := ih fun k hk => ball k (Nat.lt_succ_of_lt hk)
    rw [iterate_succ_apply']
    apply (M.energyGap_triangle h _ (T α) α).trans
    linarith only [d,prev,mul_le_mul_of_nonneg_right hq (M.energyGap_nonneg h (T^[m] α) α)]

theorem energy_orbit_tail (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose)
    {T : SmoothPotentialTriple → SmoothPotentialTriple} {a K q : ℝ}
    (step : ∀ α β, M.WeightedEnergyBall a K α → M.WeightedEnergyBall a K β →
      M.energyGap (T β) (T α) ≤ q * M.energyGap β α)
    (qp : 0 ≤ q) (hq : q ≤ 1/4)
    (α : SmoothPotentialTriple) (n m : ℕ) (ball : ∀ k < n+m, M.WeightedEnergyBall a K (T^[k] α)) :
    M.energyGap (T^[n+m] α) (T^[n] α) ≤ q^n * (4*M.energyGap (T α) α) := by
  induction n with
  | zero =>
    rw [Nat.zero_add,iterate_zero_apply,pow_zero,one_mul]
    exact M.energy_orbit_radius h det step hq α m (by simpa using ball)
  | succ n ih =>
    rw [Nat.succ_add,iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc]
    exact (step _ _ (ball n (by omega)) (ball (n+m) (by omega))).trans
      (mul_le_mul_of_nonneg_left (ih (fun k hk => ball k (by omega))) qp)

theorem energy_orbit_cauchy (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose)
    {T : SmoothPotentialTriple → SmoothPotentialTriple} {a K q : ℝ}
    (step : ∀ α β, M.WeightedEnergyBall a K α → M.WeightedEnergyBall a K β →
      M.energyGap (T β) (T α) ≤ q * M.energyGap β α)
    (qp : 0 ≤ q) (hq : q ≤ 1/4)
    (α : SmoothPotentialTriple) (ball : ∀ k : ℕ, M.WeightedEnergyBall a K (T^[k] α)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, M.energyGap (T^[n+m] α) (T^[n] α) < ε := by
  intro ε ep
  have lim : Tendsto (fun n : ℕ => q^n * (4*M.energyGap (T α) α)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one qp (hq.trans_lt (by norm_num))).mul_const
      (4*M.energyGap (T α) α)
  obtain ⟨N,b⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds ep))
  exact ⟨N,fun n hn m =>
    (M.energy_orbit_tail h det step qp hq α n m (fun k _ => ball k)).trans_lt (b n hn)⟩


end Ricci5.Kummer.Forms.IndependentMarking
