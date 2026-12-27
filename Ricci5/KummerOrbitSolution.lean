import Ricci5.KummerOrbitStokes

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



/-- Weak identities in the selected surface frames. No smooth representative is
assumed. The constant H in pointwise convergence can depend on the point. -/
structure EnergySolution (M : IndependentMarking) (A : Mat) (a K q D : ℝ)
    (u : ℕ → SmoothPotentialTriple) (X : Resolved → Fin 3 → Two) : Prop where
  closed : M.WeakFrameClosed X
  moments : M.FrameMoments X
  equation : ∀ᵐ y ∂flatMeasure, M.FrameSolution A y (X y)
  weight : ∀ᵐ y ∂flatMeasure, 0 ≤ M.frameDensity y (X y) ∧
    (physicalWeight a y)^2 * M.frameDensity y (X y) ≤ (K*errorSize a)^2
  convergence : ∀ᵐ y ∂flatMeasure,
    Tendsto (fun n => frameExact (u n) (M.atlas.frame y)) atTop (𝓝 (X y)) ∧
    ∃ H : ℝ, 0 ≤ H ∧ ∀ i n, dist (frameExact (u n) (M.atlas.frame y) i) (X y i) ≤ H / 2^n
  energy : ∀ n : ℕ,
    let f := fun y => M.frameDensity y (X y - frameExact (u n) (M.atlas.frame y))
    (∀ᵐ y ∂flatMeasure, 0 ≤ f y) ∧ Integrable f flatMeasure ∧
    (∫ y, f y ∂flatMeasure) ≤ q^n * D

theorem energy_solution (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    {g : GaugeMetric} {a K q D : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (sq : q < 1/16)
    (hd : 0 ≤ D) (u : ℕ → SmoothPotentialTriple)
    (eq : ∀ n, M.SolvesBalanceStep g A (u n) (u (n+1)))
    (stay : ∀ n, M.WeightedEnergyBall a K (u n))
    (tail : ∀ n m : ℕ, M.energyGap (u (n+m)) (u n) ≤ q^n * D) :
    ∃ X, M.EnergySolution A a K q D u X := by
  let U (y : Resolved) (n : ℕ) := frameExact (u n) (M.atlas.frame y)
  let X (y : Resolved) := limUnder atTop (U y)
  have cv : ∀ᵐ y ∂flatMeasure, Tendsto (U y) atTop (𝓝 (X y)) ∧
      ∃ H : ℝ, 0 ≤ H ∧ ∀ i n, dist (U y n i) (X y i) ≤ H / 2^n := by
    filter_upwards [M.frame_gap_limit h u hq sq (fun n => tail n 1)] with y hy
    obtain ⟨Z,H,hH,hZ⟩ := hy
    have l : Tendsto (U y) atTop (𝓝 Z) := tendsto_pi_nhds.mpr fun i => (hZ i).1
    rw [show X y = Z from l.limUnder_eq]
    exact ⟨l,H,hH,fun i => (hZ i).2⟩
  have hu : ∀ᵐ y ∂flatMeasure, Tendsto (U y) atTop (𝓝 (X y)) := cv.mono fun _ z => z.1
  obtain ⟨cl,mo⟩ := M.frame_stokes h det ha u stay X hu
  refine ⟨X,cl,mo,?_,?_,cv,?_⟩
  · filter_upwards [hu] with y hy
    exact M.frame_solution_of_limit hn u eq (tendsto_pi_nhds.mp hy)
  · filter_upwards [hu] with y hy
    refine ⟨?_,M.frameDensity_weight stay hy⟩
    apply ge_of_tendsto ((M.frameDensity_cont y).continuousAt.tendsto.comp hy)
    exact Eventually.of_forall fun n => M.tripleEnergy_nonneg h (u n).val y
  · intro n f
    let F (m : ℕ) := M.tripleEnergy ((u m).val - (u n).val)
    have lim : ∀ᵐ y ∂flatMeasure, Tendsto (fun m => F m y) atTop (𝓝 (f y)) := by
      filter_upwards [hu] with y hy
      apply ((M.frameDensity_cont y).continuousAt.tendsto.comp (hy.sub_const (U y n))).congr
      exact fun m => M.frameDensity_sub y (u m) (u n)
    have nn : ∀ᵐ y ∂flatMeasure, 0 ≤ f y := by
      filter_upwards [lim] with y hy
      exact ge_of_tendsto hy (Eventually.of_forall fun m => M.tripleEnergy_nonneg h _ _)
    have bd := M.frameDensity_tail h u X hu tail n
    have hm : AEStronglyMeasurable f flatMeasure :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun m => (M.energyGap_integrable h (u m) (u n)).aestronglyMeasurable) lim
    have hi : Integrable f flatMeasure := by
      refine ⟨hm,?_⟩
      unfold HasFiniteIntegral
      apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=q^n * D))
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) bd
      filter_upwards [nn] with y hy
      rw [Real.enorm_eq_ofReal hy]
    refine ⟨nn,hi,?_⟩
    rw [←ofReal_integral_eq_lintegral_ofReal hi nn] at bd
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ q^n*D)).mp bd

end Ricci5.Kummer.Forms.IndependentMarking
