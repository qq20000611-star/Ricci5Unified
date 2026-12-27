import Ricci5.KummerOrbitPatchInput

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

/-- The constants for the last iterate do not depend on the bootstrap radius k. -/
theorem patch_prefix {L : Set RowJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, negativeKernel z.1) {W : ℝ} (wp : 0 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, ∃ d : ℝ, 0 < d ∧ ∀ a ∈ Ioo (0:ℝ) d,
    ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool}, M.Realizes p s →
    M.densityClose → ∀ {A : Mat}, A * intersection p * Aᵀ = 1 →
    ∀ {g : GaugeMetric} {T : SmoothPotentialTriple → SmoothPotentialTriple},
    (∀ b, M.SolvesBalanceStep g A b (T b)) →
    ∀ N : ℕ, (∀ j < N, M.WeightedEnergyBall a k (T^[j] originTriple)) →
    ∀ (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t D E : ℝ}, 0 < r → 0 < t →
    0 ≤ D → D ≤ W*(gain a)^2 → 0 ≤ E → M.RegularPatch A L W D i o r t →
    (∀ j ≤ N, M.patchIntegral i o r t (T^[j] originTriple) ≤ E) →
    SmoothWindow (chartTriple i o r t (T^[N] originTriple)) (C*(D+E)) := by
  obtain ⟨H,ε,hp,ep,smooth⟩ := patch_smoothing hl kn wp
  obtain ⟨G,gp,input⟩ := patch_input hl kn
  have vp := patchVolume_pos
  refine ⟨H*(patchVolume+G),by positivity,?_⟩
  intro k
  let V (a : ℝ) := patchVolume*(G*(k*gain a)^2 + W*(gain a)^2)
  have ct : Continuous (fun a => H*V a) := by
    have c : Continuous gain := continuous_id.rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 77/32))
    unfold V
    fun_prop
  have ev : ∀ᶠ a in 𝓝 (0:ℝ), H*V a < ε :=
    ct.continuousAt.eventually_lt continuousAt_const (by simpa [V,gain,Real.zero_rpow] using ep)
  obtain ⟨d,dp,small⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨d,dp,?_⟩
  intro a ha M p s h det A hn g T sol N prev i inst o r t D E hr ht dn du en patch mass
  have tiny : H*V a ≤ ε :=
    (small (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos ha.1];exact ha.2))).le
  have centers (m : ℕ) (hm : m < N) : M.PatchCenter A L W D (T^[m] originTriple) ε := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro u iu z f b fp bp reg l ls len
      have bd := smooth M hn sol u z fp bp reg m (fun j hj => ih j hj (hj.trans hm))
        (V a) (by unfold V;positivity)
        (fun j hj t' _ lt =>
          (input M h det u z fp bp reg.1 reg.2.1.1.1 _ t' lt).1 ha.1 (prev j (hj.trans_lt hm))
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) vp.le))
        (fun t' _ lt => reg.2.2.integral dn lt (mul_le_mul_of_nonneg_left
          (du.trans (le_add_of_nonneg_left (by positivity))) vp.le))
      exact (bd.2 l ls len).trans tiny
  rw [mul_assoc]
  refine smooth M hn sol i o hr ht patch N centers _ (by positivity) ?_ ?_
  · intro j hj u _ lt
    exact (input M h det i o hr ht patch.1 patch.2.1.1.1 _ u lt).2
      (mul_le_mul (le_add_of_nonneg_left vp.le) ((mass j hj).trans (le_add_of_nonneg_left dn))
        (by
          unfold patchIntegral
          exact integral_nonneg fun _ => M.tripleEnergy_nonneg h _ _) (by positivity))
  intro u _ lt
  exact patch.2.2.integral dn lt (mul_le_mul (le_add_of_nonneg_right gp.le)
    (le_add_of_nonneg_right en) dn (by positivity))

end Ricci5.Kummer.Forms.IndependentMarking
