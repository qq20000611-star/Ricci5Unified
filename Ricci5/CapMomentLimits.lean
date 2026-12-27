import Ricci5.PeriodMoments
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The zero moments in a blowing-up core pass to the limit using a geometric,
not necessarily L², pairing tail. Shell zero may include the entire central region. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace Ricci5.CapMoments
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def ratio (σ : ℝ) := (2:ℝ)^(-σ)

theorem ratio_pos (σ : ℝ) : 0 < ratio σ := Real.rpow_pos_of_pos (by norm_num) _
theorem ratio_lt_one {σ : ℝ} (hσ : 0 < σ) : ratio σ < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hσ)

structure ShellBounds (μ : Measure X) (S : ℕ → Set X) (q w : X → H) (σ Q W V : ℝ) : Prop where
  finite : ∀ j, μ (S j) ≠ ⊤
  volume : ∀ j, μ.real (S j) ≤ V*((2:ℝ)^j)^4
  measurable : ∀ j, AEStronglyMeasurable (fun x => ⟪q x,w x⟫_ℝ) (μ.restrict (S j))
  test : ∀ j, ∀ᵐ x ∂μ.restrict (S j), ‖q x‖ ≤ Q/((2:ℝ)^j)^4
  field : ∀ j, ∀ᵐ x ∂μ.restrict (S j), ‖w x‖ ≤ W*ratio σ^j

namespace ShellBounds
variable {μ : Measure X} {S : ℕ → Set X} {q w : X → H} {σ Q W V : ℝ}
  (h : ShellBounds μ S q w σ Q W V)
include h

theorem pointwise (hQ : 0 ≤ Q) (j : ℕ) :
    ∀ᵐ x ∂μ.restrict (S j), ‖⟪q x,w x⟫_ℝ‖ ≤ (Q/((2:ℝ)^j)^4)*(W*ratio σ^j) := by
  filter_upwards [h.test j,h.field j] with x hq hw
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hq hw (norm_nonneg _) (by positivity))

theorem local_integrable (hQ : 0 ≤ Q) (j : ℕ) :
    IntegrableOn (fun x => ⟪q x,w x⟫_ℝ) (S j) μ :=
  (integrableOn_const (C := (Q/((2:ℝ)^j)^4)*(W*ratio σ^j)) (h.finite j)).mono'
    (h.measurable j) (h.pointwise hQ j)

theorem norm_mass (hQ : 0 ≤ Q) (hW : 0 ≤ W) (j : ℕ) :
    (∫ x in S j, ‖⟪q x,w x⟫_ℝ‖ ∂μ) ≤ (Q*W*V)*(ratio σ)^j := by
  have hb := h.pointwise hQ j
  have hr := (ratio_pos σ).le
  have ha := norm_setIntegral_le_of_norm_le_const_ae (μ := μ) (s := S j)
    (f := fun x => ‖⟪q x,w x⟫_ℝ‖) (h.finite j).lt_top
    (by simpa only [norm_norm] using! hb)
  calc
    _ ≤ ‖∫ x in S j, ‖⟪q x,w x⟫_ℝ‖ ∂μ‖ := le_abs_self _
    _ ≤ _ := ha
    _ ≤ ((Q/((2:ℝ)^j)^4)*(W*ratio σ^j))*(V*((2:ℝ)^j)^4) :=
      mul_le_mul_of_nonneg_left (h.volume j) (by positivity)
    _ = _ := by field_simp

theorem integrable_union (hσ : 0 < σ) (hQ : 0 ≤ Q) (hW : 0 ≤ W) :
    IntegrableOn (fun x => ⟪q x,w x⟫_ℝ) (⋃ j, S j) μ := by
  apply integrableOn_iUnion_of_summable_integral_norm (h.local_integrable hQ)
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (h.norm_mass hQ hW) ((summable_geometric_of_lt_one (ratio_pos σ).le (ratio_lt_one hσ)).mul_left (Q*W*V))

/-- Explicit bound for all omitted absolute pairings, starting at any dyadic radius. -/
theorem tail (hs : ∀ j, MeasurableSet (S j)) (hdis : Pairwise (Disjoint on S))
    (hσ : 0 < σ) (hQ : 0 ≤ Q) (hW : 0 ≤ W) (N : ℕ) :
    (∫ x in ⋃ k, S (N+k), ‖⟪q x,w x⟫_ℝ‖ ∂μ) ≤ Q*W*V * ratio σ^N / (1-ratio σ) := by
  have hr := hasSum_geometric_of_lt_one (ratio_pos σ).le (ratio_lt_one hσ)
  have hmaj : HasSum (fun k : ℕ => Q*W*V*ratio σ^(N+k)) (Q*W*V*ratio σ^N/(1-ratio σ)) := by
    simpa only [pow_add, ← mul_assoc,div_eq_mul_inv] using! hr.mul_left (Q*W*V*ratio σ^N)
  have hi : IntegrableOn (fun x => ‖⟪q x,w x⟫_ℝ‖) (⋃ j, S j) μ :=
    (h.integrable_union hσ hQ hW).norm
  have htail := IntegrableOn.mono_set hi (iUnion_subset fun k => subset_iUnion S (N+k))
  have hd : Pairwise (Disjoint on fun k => S (N+k)) := fun _ _ hne => hdis (by omega)
  exact hasSum_le (fun k => h.norm_mass hQ hW (N+k))
    (hasSum_integral_iUnion (fun k => hs (N+k)) hd htail) hmaj
end ShellBounds

/-- Local bounds and measurability pass to the limiting material fields. -/
theorem bounds_of_local_convergence {μ : Measure X} {S : ℕ → Set X}
    {q w : ℕ → X → H} {u v : X → H} {σ Q W V : ℝ}
    (hn : ∀ n, ShellBounds μ S (q n) (w n) σ Q W V)
    (hq : ∀ k, ∀ᵐ x ∂μ.restrict (S k), Tendsto (fun n => q n x) atTop (𝓝 (u x)))
    (hw : ∀ k, ∀ᵐ x ∂μ.restrict (S k), Tendsto (fun n => w n x) atTop (𝓝 (v x))) :
    ShellBounds μ S u v σ Q W V where
  finite := (hn 0).finite
  volume := (hn 0).volume
  measurable k := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hn n).measurable k) (by
    filter_upwards [hq k,hw k] with x hqx hwx
    exact hqx.inner hwx)
  test k := by
    filter_upwards [hq k,ae_all_iff.mpr (fun n => (hn n).test k)] with x hx hb
    exact le_of_tendsto hx.norm (.of_forall hb)
  field k := by
    filter_upwards [hw k,ae_all_iff.mpr (fun n => (hn n).field k)] with x hx hb
    exact le_of_tendsto hx.norm (.of_forall hb)

/-- Measures may vary with n. Only the integrals on each fixed shell have to converge. -/
theorem moments_tendsto {S : ℕ → Set X} (hs : ∀ k, MeasurableSet (S k)) (hd : Pairwise (Disjoint on S))
    (μn : ℕ → Measure X) (μ : Measure X) (q w : ℕ → X → H) (u v : X → H)
    {σ Q W V : ℝ} (hσ : 0 < σ) (hQ : 0 ≤ Q) (hW : 0 ≤ W)
    (hn : ∀ n, ShellBounds (μn n) S (q n) (w n) σ Q W V) (hlim : ShellBounds μ S u v σ Q W V)
    (hlocal : ∀ k, Tendsto (fun n => ∫ x in S k, ⟪q n x,w n x⟫_ℝ ∂μn n) atTop
      (𝓝 (∫ x in S k, ⟪u x,v x⟫_ℝ ∂μ))) :
    Tendsto (fun n => ∫ x in ⋃ k, S k, ⟪q n x,w n x⟫_ℝ ∂μn n) atTop
      (𝓝 (∫ x in ⋃ k, S k, ⟪u x,v x⟫_ℝ ∂μ)) := by
  have ht := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (ratio_pos σ).le (ratio_lt_one hσ)).mul_left (Q*W*V)) hlocal
    (.of_forall fun n k => (norm_integral_le_integral_norm _).trans ((hn n).norm_mass hQ hW k))
  have eqn (n : ℕ) := (hasSum_integral_iUnion hs hd ((hn n).integrable_union hσ hQ hW)).tsum_eq
  have eql := (hasSum_integral_iUnion hs hd (hlim.integrable_union hσ hQ hW)).tsum_eq
  simpa only [eqn,eql] using! ht

/-- On fixed material coordinates, pointwise local convergence and the displayed
shell estimates preserve a zero moment. No global L² convergence is an input. -/
theorem zero_limit_of_local_fields {S : ℕ → Set X} (hs : ∀ k, MeasurableSet (S k))
    (hd : Pairwise (Disjoint on S)) (μ : Measure X) (q w : ℕ → X → H) (u v : X → H)
    {σ Q W V : ℝ} (hσ : 0 < σ) (hQ : 0 ≤ Q) (hW : 0 ≤ W)
    (hn : ∀ n, ShellBounds μ S (q n) (w n) σ Q W V)
    (hq : ∀ k, ∀ᵐ x ∂μ.restrict (S k), Tendsto (fun n => q n x) atTop (𝓝 (u x)))
    (hw : ∀ k, ∀ᵐ x ∂μ.restrict (S k), Tendsto (fun n => w n x) atTop (𝓝 (v x)))
    (hz : ∀ n, ∫ x in ⋃ k, S k, ⟪q n x,w n x⟫_ℝ ∂μ = 0) :
    ∫ x in ⋃ k, S k, ⟪u x,v x⟫_ℝ ∂μ = 0 := by
  have hlocal (k : ℕ) : Tendsto (fun n => ∫ x in S k, ⟪q n x,w n x⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x in S k, ⟪u x,v x⟫_ℝ ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (Q/((2:ℝ)^k)^4)*(W*ratio σ^k))
      (fun n => (hn n).measurable k) (integrableOn_const ((hn 0).finite k)) (fun n => (hn n).pointwise hQ k)
    filter_upwards [hq k,hw k] with x hqx hwx
    exact hqx.inner hwx
  have ht := moments_tendsto hs hd (fun _ => μ) μ q w u v hσ hQ hW hn
    (bounds_of_local_convergence hn hq hw) hlocal
  simp only [hz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds
end Ricci5.CapMoments
