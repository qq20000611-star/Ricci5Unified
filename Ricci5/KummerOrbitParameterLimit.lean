import Ricci5.KummerOrbitParameterStep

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
open Metric


variable {M N : IndependentMarking} {A B : Mat} {δ : ℝ} {p q : Labels} {s t : Tip → Bool}

theorem ParameterChange.iterates (c : ParameterChange M N A B δ) (small : δ ≤ 1/24)
    (hm : M.Realizes p s) (hn : N.Realizes q t) (dm : M.densityClose) (dn : N.densityClose)
    (am : A * intersection p * Aᵀ = 1) (bn : B * intersection q * Bᵀ = 1)
    {u v : ℕ → SmoothPotentialTriple} {g f : GaugeMetric} (init : v 0 = u 0)
    (ea : ∀ n, M.SolvesBalanceStep g A (u n) (u (n+1)))
    (eb : ∀ n, N.SolvesBalanceStep f B (v n) (v (n+1)))
    (ha : ∀ n y, M.tripleEnergy (u n).val y ≤ 1/64)
    (hb : ∀ n y, N.tripleEnergy (v n).val y ≤ 1/64) (n : ℕ) :
    M.energyGap (v n) (u n) ≤ 864 * flatMeasure.real univ * δ := by
  induction n with
  | zero =>
    rw [init,M.energyGap_self hm dm]
    exact mul_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) c.nonneg
  | succ n ih =>
    apply (c.energy_step small hm hn dm dn am bn (ea n) (eb n) (ha n) (hb n)
      (fun y => (hb _ y).trans (by norm_num))).trans
    linarith only [ih]

theorem energy_fatou {f : ℕ → Resolved → ℝ} {F : Resolved → ℝ} {D : ℝ}
    (fi : ∀ n, Integrable (f n) flatMeasure) (fn : ∀ n y, 0 ≤ f n y)
    (cv : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => f n y) atTop (𝓝 (F y)))
    (bd : ∀ n, (∫ y, f n y ∂flatMeasure) ≤ D) :
    (∀ᵐ y ∂flatMeasure, 0 ≤ F y) ∧ Integrable F flatMeasure ∧ (∫ y, F y ∂flatMeasure) ≤ D := by
  have nn : ∀ᵐ y ∂flatMeasure, 0 ≤ F y :=
    cv.mono fun y hy => ge_of_tendsto hy (Eventually.of_forall fun n => fn n y)
  let g := fun n y => ENNReal.ofReal (f n y)
  have gm (n) : AEMeasurable (g n) flatMeasure := (fi n).aemeasurable.ennreal_ofReal
  have b (n) : (∫⁻ y, g n y ∂flatMeasure) ≤ ENNReal.ofReal D := by
    unfold g
    rw [←ofReal_integral_eq_lintegral_ofReal (fi n) (Eventually.of_forall (fn n))]
    exact ENNReal.ofReal_le_ofReal (bd n)
  have lim : (∫⁻ y, ENNReal.ofReal (F y) ∂flatMeasure) ≤ ENNReal.ofReal D := by
    refine le_trans ?_ ((lintegral_liminf_le' (u:=atTop) gm).trans
      (liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall b))))
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [cv] with y hy
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hy).liminf_eq.symm
  have hi : Integrable F flatMeasure := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (fi n).aestronglyMeasurable) cv,?_⟩
    unfold HasFiniteIntegral
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=D))
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) lim
    exact nn.mono fun y hy => Real.enorm_eq_ofReal hy
  rw [←ofReal_integral_eq_lintegral_ofReal hi nn] at lim
  exact ⟨nn,hi,(ENNReal.ofReal_le_ofReal_iff ((integral_nonneg (fn 0)).trans (bd 0))).mp lim⟩

def LimitGap (M N : IndependentMarking) (u v : ℕ → SmoothPotentialTriple)
    (y : Resolved) := M.frameDensity y (N.atlasLimit v y - M.atlasLimit u y)

theorem limit_gap_bound (hm : M.Realizes p s) (atlas : M.atlas = N.atlas)
    {u v : ℕ → SmoothPotentialTriple} {D : ℝ}
    (hu : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => frameExact (u n) (M.atlas.frame y))
      atTop (𝓝 (M.atlasLimit u y)))
    (hv : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => frameExact (v n) (N.atlas.frame y))
      atTop (𝓝 (N.atlasLimit v y)))
    (bd : ∀ n, M.energyGap (v n) (u n) ≤ D) :
    (∀ᵐ y ∂flatMeasure, 0 ≤ M.LimitGap N u v y) ∧ Integrable (M.LimitGap N u v) flatMeasure ∧
      (∫ y, M.LimitGap N u v y ∂flatMeasure) ≤ D := by
  apply energy_fatou (fun n => M.energyGap_integrable hm (v n) (u n))
    (fun n => M.tripleEnergy_nonneg hm _) _ bd
  filter_upwards [hu,hv] with y hy hz
  rw [←atlas] at hz
  exact ((M.frameDensity_cont y).continuousAt.tendsto.comp (hz.sub hy)).congr
    (fun n => M.frameDensity_sub y (v n) (u n))

end Ricci5.Kummer.Forms.IndependentMarking
