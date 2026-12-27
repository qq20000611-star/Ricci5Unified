import Ricci5.KummerOrbitStepIntegral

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

def forcingMass (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain] (o : C2)
    (r t : ℝ) (K : Set C2) (χ : C2 → ℝ) (v : C2) (A : Mat) (b : SmoothPotentialTriple) :=
  ∫ x in K, M.dataMass i o r t χ v A b x ∂windowHaar

def DerivativePrefix (M : IndependentMarking) (A : Mat) (T : SmoothPotentialTriple → SmoothPotentialTriple)
    (a k : ℝ) (i : ChartIndex) [Nonempty i.domain] (o : C2) (r t : ℝ)
    (K : Set C2) (χ : C2 → ℝ) (H : ℝ) : Prop :=
  ∀ v : C2, ‖v‖ ≤ 1 → ∀ n : ℕ, (∀ j ≤ n, M.WeightedEnergyBall a k (T^[j] originTriple)) →
    ∀ d : ℝ, 0 ≤ d →
    (∀ j ≤ n, M.forcingMass i o r t K χ v A (T^[j+1] originTriple) ≤ d) →
    localMass i o r t K χ v (T^[n+1] originTriple) ≤ H * d

theorem small_derivative_factor (H G k : ℝ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a ∈ Ioo (0:ℝ) a₀,
      H * (6 * crossBound^2 * (G * (k * gain a)^2)) ≤ 1/2 := by
  have ct : Continuous (fun a => H * (6 * crossBound^2 * (G * (k * gain a)^2))) := by
    have c : Continuous gain := continuous_id.rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 77/32))
    fun_prop
  have e : ∀ᶠ a in 𝓝 (0:ℝ), H * (6 * crossBound^2 * (G * (k * gain a)^2)) < 1/2 :=
    ct.continuousAt.eventually_lt continuousAt_const (by norm_num [gain,Real.zero_rpow])
  obtain ⟨a₀,hp,sub⟩ := Metric.mem_nhds_iff.mp e
  exact ⟨a₀,hp,fun a ha => (sub (mem_ball_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos ha.1];exact ha.2))).le⟩

/-- The input is assumed small only through step n. The conclusion estimates
step n+1 on the very same support, including the first possible exit. -/
theorem uniform_derivative_prefix {L : Set RowJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, negativeKernel z.1) {K : Set C2} (hk : IsCompact K)
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ K) :
    ∃ H : ℝ, 0 < H ∧ ∀ k : ℝ, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a ∈ Ioo (0:ℝ) a₀,
      ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool}, M.Realizes p s →
      M.densityClose → ∀ (A : Mat), A * intersection p * Aᵀ = 1 →
      ∀ (g : GaugeMetric) (T : SmoothPotentialTriple → SmoothPotentialTriple),
      (∀ b, M.SolvesBalanceStep g A b (T b)) →
      ∀ (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ}, 0 < r → 0 < t →
        K ⊆ M.zoomDomain i o r t → MapsTo (rowJet (M.scaledRows i o r t)) K L →
        M.DerivativePrefix A T a k i o r t K χ H := by
  obtain ⟨H,hp,est⟩ := weighted_caccioppoli hl kn hk hc sup
  obtain ⟨G,gp,amp⟩ := scaled_control hl kn
  refine ⟨2*H,by positivity,?_⟩
  intro k
  obtain ⟨a₀,ap,small⟩ := small_derivative_factor H G k
  refine ⟨a₀,ap,?_⟩
  intro a ha M p s h det A hn g T sol i inst o r t hr ht sub rows v hv n prev d dp bd
  let u (j : ℕ) := T^[j] originTriple
  let E := localMass i o r t K χ v
  have step (j : ℕ) (hj : j ≤ n) : E (u (j+1)) ≤ H * d + 1/2 * E (u j) := by
    have eq : M.SolvesBalanceStep g A (u j) (u (j+1)) := by
      unfold u;rw [iterate_succ_apply'];exact sol _
    have l (x) (hx : x ∈ K) :
        ‖chartTriple i o r t (u j) x‖^2 ≤ G * (k * gain a)^2 :=
      (amp M h det i o hr ht x (sub hx) (rows hx) (u j)).trans
        (mul_le_mul_of_nonneg_left ((prev j hj).uniform h ha.1 _) gp.le)
    exact (eq.integrated_local hn hk hc hp est i o hr ht sub rows hv l).trans
      (add_le_add (mul_le_mul_of_nonneg_left (bd j hj) hp.le)
        (mul_le_mul_of_nonneg_right (small a ha) (localMass_nonneg _ _ _ _ _ _ _ _)))
  have all (j : ℕ) (hj : j ≤ n+1) : E (u j) ≤ 2*H*d := by
    induction j with
    | zero =>
      change localMass i o r t K χ v originTriple ≤ _
      rw [localMass_zero];positivity
    | succ j ih =>
      linarith only [step j (by omega),ih (by omega)]
  exact all (n+1) le_rfl

end Ricci5.Kummer.Forms.IndependentMarking
