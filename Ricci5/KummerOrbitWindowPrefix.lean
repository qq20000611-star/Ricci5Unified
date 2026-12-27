import Ricci5.KummerOrbitWindowInput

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def WindowBounds (M : IndependentMarking) (b : SmoothPotentialTriple) (D : ℝ) : Prop :=
  ∀ (w : Torus) [Nonempty (ChartIndex.window w).domain] (o : C2) {r : ℝ}, 0 < r →
    closedBall (0:C2) 2 ⊆ M.zoomDomain (.window w) o r r →
    SmoothWindow (chartTriple (.window w) o r r b) (D / r^4)

/-- Arbitrarily long initial segments, including the first possible exit.
Only the order-zero estimate is required of the preceding iterates. -/
theorem window_regular_prefix :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, ∃ d : ℝ, 0 < d ∧ ∀ a ∈ Ioo (0:ℝ) d,
    ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool}, M.Realizes p s →
    M.densityClose → ∀ {A : Mat}, A * intersection p * Aᵀ = 1 →
    ∀ {g : GaugeMetric} {T : SmoothPotentialTriple → SmoothPotentialTriple},
    (∀ b, M.SolvesBalanceStep g A b (T b)) →
    ∀ N : ℕ, (∀ j < N, M.WeightedEnergyBall a k (T^[j] originTriple)) →
    ∀ D : ℝ, 0 ≤ D → (∀ j ≤ N, M.energyGap (T^[j] originTriple) originTriple ≤ D) →
    M.WindowBounds (T^[N] originTriple) (C*D) := by
  obtain ⟨H,ε,hp,ep,smooth⟩ := window_smoothing
  obtain ⟨G,F,gp,fp,input⟩ := window_input
  refine ⟨H*F,by positivity,?_⟩
  intro k
  have ct : Continuous (fun a => H*(G*(k*gain a)^2)) := by
    have c : Continuous gain := continuous_id.rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 77/32))
    fun_prop
  have ev : ∀ᶠ a in 𝓝 (0:ℝ), H*(G*(k*gain a)^2) < ε :=
    ct.continuousAt.eventually_lt continuousAt_const (by simpa [gain,Real.zero_rpow] using ep)
  obtain ⟨d,dp,small⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨d,dp,?_⟩
  intro a ha M p s h det A hn g T sol N prev D dn energy
  have tiny : H*(G*(k*gain a)^2) ≤ ε :=
    (small (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos ha.1];exact ha.2))).le
  have centers (i : ℕ) (hi : i < N) : M.CenterBound (T^[i] originTriple) ε := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro w inst o r hr sub l hs len
      have b := smooth M h hn sol w o hr sub i (fun j hj => ih j hj (hj.trans hi))
        (G*(k*gain a)^2) (by positivity) (fun j hj t _ lt =>
          (input M h det w o hr sub _ t lt).1 ha.1 (prev j (hj.trans_lt hi)))
      exact (b.2 l hs len).trans tiny
  intro w inst o r hr sub
  rw [mul_assoc,div_eq_mul_inv,mul_assoc H]
  exact smooth M h hn sol w o hr sub N centers (F*D/r^4) (by positivity)
    (fun j hj t _ lt => (input M h det w o hr sub _ t lt).2 (energy j hj))

theorem window_orbit_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, ∃ d : ℝ, 0 < d ∧ ∀ R ∈ Ioo (0:ℝ) d,
    ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool}, M.Realizes p s →
    M.densityClose → ∀ {A : Mat}, A * intersection p * Aᵀ = 1 →
    ∀ {g : GaugeMetric} {T : SmoothPotentialTriple → SmoothPotentialTriple},
    (∀ b, M.SolvesBalanceStep g A b (T b)) →
    4*(k*gain (R^8))^2 ≤ 1/4 → ∀ L ≥ (0:ℝ), M.energyGap (T originTriple) originTriple ≤ L*R^60 →
    ∀ n : ℕ, (∀ j ≤ n, M.WeightedEnergyBall (R^8) k (T^[j] originTriple)) →
    M.WindowBounds (T^[n+1] originTriple) (C*(4*(L*R^60))) := by
  obtain ⟨C,cp,all⟩ := window_regular_prefix
  refine ⟨C,cp,?_⟩
  intro k
  obtain ⟨d,dp,get⟩ := all k
  refine ⟨min d 1,lt_min dp one_pos,?_⟩
  intro R hR M p s h det A hn g T sol hq L lp base n prev
  have ra : R ∈ Ioc (0:ℝ) 1 := ⟨hR.1,(lt_min_iff.mp hR.2).2.le⟩
  have ha : R^8 ∈ Ioo (0:ℝ) d := ⟨pow_pos ra.1 _,
    (pow_le_of_le_one ra.1.le ra.2 (by decide : (8:ℕ) ≠ 0)).trans_lt (lt_min_iff.mp hR.2).1⟩
  have step (a b) (wa : M.WeightedEnergyBall (R^8) k a) (wb : M.WeightedEnergyBall (R^8) k b) :=
    (sol a).energy_contraction (sol b) h hn det (wa.uniform h ha.1) (wb.uniform h ha.1)
  have nn : 0 ≤ 4*(L*R^60) := by have := ra.1;positivity
  apply get _ ha M h det hn sol (n+1) (fun j hj => prev j (by omega)) _ nn
  intro j hj
  exact (M.energy_orbit_radius h det step hq originTriple j
    (fun i hi => prev i (by omega))).trans (mul_le_mul_of_nonneg_left base (by norm_num))

end Ricci5.Kummer.Forms.IndependentMarking
