import Ricci5.KummerEnergySeparation
import Ricci5.KummerWeightedResponse

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The derivative energy ball with the physical weight for δ = -1/4. -/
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

open RealGeometry.GaugeWeight (radius_lower)

def WeightedEnergyBall (M : IndependentMarking) (a K : ℝ) (α : SmoothPotentialTriple) : Prop :=
  ∀ y, (physicalWeight a y)^2 * M.tripleEnergy α.val y ≤ (K*errorSize a)^2

theorem WeightedEnergyBall.uniform {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    {a K : ℝ} {α : SmoothPotentialTriple} (w : M.WeightedEnergyBall a K α)
    (h : M.Realizes p s) (ha : 0 < a) (y : Resolved) :
    M.tripleEnergy α.val y ≤ (K*gain a)^2 := by
  have c := Real.rpow_pos_of_pos ha (5/4:ℝ)
  have lo : a^(5/4:ℝ) ≤ physicalWeight a y :=
    Real.rpow_le_rpow ha.le (radius_lower ha y) (by norm_num)
  have e : errorSize a = a^(5/4:ℝ) * gain a := by
    rw [errorSize,gain,← Real.rpow_add ha]; norm_num
  apply le_of_mul_le_mul_left _ (pow_pos c 2)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.le lo 2)
    (M.tripleEnergy_nonneg h _ _)).trans ((w y).trans ?_)
  rw [e]
  exact le_of_eq (by ring)

theorem uniform_densityClose (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r, ∀ (p u : Labels) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → M.densityClose := by
  obtain ⟨H,_,get⟩ := determinant_error C
  have ct : Continuous (fun R : ℝ => H * R^28) := continuous_const.mul (continuous_id.pow 28)
  have small : ∀ᶠ R in 𝓝 (0:ℝ), H * R^28 < 1/2 :=
    ct.continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨min r 1,lt_min rp one_pos,?_⟩
  intro R hr p u s M h hm y
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hr.2
  have hs : H * R^28 < 1/2 := inc (mem_ball_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos hr.1]; exact rl))
  exact (get R ⟨hr.1,rt.le⟩ p u s M h hm y).2.1.trans hs.le

theorem weighted_balance_map (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : GaugeMetric)
    (gap : ∀ y, adjointGap (M.wedgeDensity y)) {A : Mat}
    (hn : A * intersection p * Aᵀ = 1) (det : M.densityClose)
    {a K : ℝ} (ha : 0 < a) (small : 4*(K*gain a)^2 < 1) :
    ∃ T : SmoothPotentialTriple → SmoothPotentialTriple,
      (∀ α β, T α = β ↔ M.SolvesBalanceStep g A α β) ∧
      (∀ α, T α = α ↔ (∀ i, M.weightedCodifferential g (α.val i) = 0) ∧
        ∀ y, M.correctedGram A α.val y = 1 ∧ (M.linearRows A α.val y)ᵀ = M.linearRows A α.val y) ∧
      (∀ α β, M.WeightedEnergyBall a K α → M.WeightedEnergyBall a K β →
        M.energyGap (T β) (T α) ≤ 4*(K*gain a)^2 * M.energyGap β α) ∧
      (∀ α β, M.WeightedEnergyBall a K α → M.WeightedEnergyBall a K β →
        T α = α → T β = β → α = β) ∧
      ∀ α β (n : ℕ), (∀ k < n, M.WeightedEnergyBall a K (T^[k] α) ∧
          M.WeightedEnergyBall a K (T^[k] β)) →
        M.energyGap (T^[n] β) (T^[n] α) ≤ (4*(K*gain a)^2)^n * M.energyGap β α := by
  obtain ⟨T,eq,fix,_⟩ := M.smooth_balance_map h hp g gap hn
  have step (α) := (eq α (T α)).mp rfl
  refine ⟨T,eq,fix,?_,?_,?_⟩
  · intro α β wa wb
    exact (step α).energy_contraction (step β) h hn det (wa.uniform h ha) (wb.uniform h ha)
  · intro α β wa wb fa fb
    exact ((eq α α).mp fa).small_unique ((eq β β).mp fb) h hp hn det small
      (wa.uniform h ha) (wb.uniform h ha)
  · intro α β n ball
    exact M.iterate_energy_bound h hn det step β α n fun k hk y =>
      ⟨(ball k hk).1.uniform h ha y,(ball k hk).2.uniform h ha y⟩


end Ricci5.Kummer.Forms.IndependentMarking
