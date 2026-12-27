import Ricci5.KummerOrbitComparisonCoercive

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

set_option synthInstance.maxHeartbeats 500000
local instance instComparisonErrorTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {b : Tip} {p : Labels} {σ : Tip → Bool}
  {R K q D H : ℝ} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {g : GaugeMetric} {Z : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}

theorem GlobalModeData.error_integral (data : M.GlobalModeData A u g Z P Q)
    (sol : M.PointwiseSolution A (R^8) K q D H u) (hr : 0 < R) (r : M.Realizes p σ)
    (d : M.densityClose) (hn : A * IndependentMarking.intersection p * Aᵀ = 1)
    (small : |K * gain (R^8)| ≤ 1/8) (hs : (M.tip b).scale.S < modeShell)
    {L : ℝ} (bound : ∀ j, Integrable (fun y => (M.comparisonProjection b A u j y)^2) flatMeasure ∧
      (∫ y, (M.comparisonProjection b A u j y)^2 ∂flatMeasure) ≤ L) :
    Integrable (M.errorEnergy b (Z b)) flatMeasure ∧
    7 * (∫ y, M.errorEnergy b (Z b) y ∂flatMeasure) ≤
      128 * (3 * L + rowSquare (M.seedMoment A u b)) := by
  let E := M.errorEnergy b (Z b)
  let T := M.modePairing (M.comparisonError b (Z b)) (M.comparisonError b (Z b))
  let f := fun y => rowSquare (fun j => M.comparisonProjection b A u j y)
  let m := rowSquare (M.seedMoment A u b)
  have it : Integrable T flatMeasure ∧ (∫ y, T y ∂flatMeasure) = 0 := data.comparison_null sol r d hs
  have fi : Integrable f flatMeasure ∧ (∫ y, f y ∂flatMeasure) ≤ 3 * L := by
    have eq : f = fun y => ∑ j, (M.comparisonProjection b A u j y)^2 := by
      funext y
      simp only [f,rowSquare,dotProduct,sq]
    rw [eq]
    refine ⟨integrable_finsetSum _ (fun j _ => (bound j).1),?_⟩
    rw [integral_finsetSum _ (fun j _ => (bound j).1)]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (bound j).2)
  have i := (fi.1.add (integrable_const m)).const_mul 128
  have j := it.1.const_mul 8
  have ae : ∀ᵐ y ∂flatMeasure, 7 * E y ≤ 128 * (f y + m) - 8 * T y :=
    (data.error_coercive sol hr r d hn small b).mono fun _ e => le_sub_iff_add_le.mpr e
  have ie : Integrable (fun y => 7 * E y) flatMeasure := by
    apply (i.sub j).mono' (aestronglyMeasurable_const.mul (data.error_measurable sol r d hs))
    filter_upwards [ae] with y hy
    have ep : 0 ≤ E y := formEnergy_nonneg r (M.atlas.frame_active y) _
    change ‖7 * E y‖ ≤ 128 * (f y + m) - 8 * T y
    rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 7 * E y)]
  have bnd := integral_mono_ae ie (i.sub j) ae
  simp only [Pi.sub_apply,integral_const_mul] at bnd
  rw [integral_sub i j] at bnd
  simp only [Pi.add_apply,integral_const_mul,integral_add fi.1 (integrable_const _),it.2] at bnd
  simp at bnd
  refine ⟨?_,bnd.trans (mul_le_mul_of_nonneg_left (add_le_add_left fi.2 m) (by norm_num))⟩
  simpa [E,←mul_assoc] using ie.const_mul (7:ℝ)⁻¹


/-- The reference squared L² norm of the difference between the fixed cutoff
form and the harmonic representative is uniformly O(a⁴), where a = R⁸. -/
theorem comparison_error_uniform {c : ℝ} (hc : 0 < c) (C K : ℝ) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 ≤ L ∧ ∀ R ∈ Ioo (0:ℝ) ε, ∀ {p v : Labels},
      (∀ b, magnitude (p b) ∈ Icc c C) → ‖v‖ ≤ c/4 →
      ∀ {M : IndependentMarking} {σ : Tip → Bool},
        M.Realizes (relativePeriod (R^8) p v) σ → M.densityClose →
        ∀ {A : Mat} {q D H : ℝ} {u : ℕ → SmoothPotentialTriple},
          M.PointwiseSolution A (R^8) K q D H u →
          A * intersection (relativePeriod (R^8) p v) * Aᵀ = 1 →
          (∀ n, M.WeightedEnergyBall (R^8) K (u n)) →
          ∀ {g Z P Q}, M.GlobalModeData A u g Z P Q → ∀ b,
          Integrable (M.errorEnergy b (Z b)) flatMeasure ∧
          (∫ y, M.errorEnergy b (Z b) y ∂flatMeasure) ≤ L * (R^8)^4 := by
  obtain ⟨ε,ep,cmp⟩ := comparison_uniform hc C
  obtain ⟨δ,L,dp,lp,proj⟩ := comparison_projection_uniform hc C K
  obtain ⟨η,op,sm⟩ := gain_small |K| 1 (by norm_num : (0:ℝ) < 1/8)
  let B := Real.pi * (shiftFactor c C)^2
  refine ⟨min ε (min δ η),128 * (3*L + 3*B^2) / 7,
    lt_min ep (lt_min dp op),by positivity,?_⟩
  intro R hr p v band hv M σ r d A q D H u sol hn stay g Z P Q data b
  obtain ⟨rp,hε,hδ,hη⟩ : 0 < R ∧ R < ε ∧ R < δ ∧ R < η := by
    simpa only [mem_Ioo,lt_min_iff] using hr
  have small : |K * gain (R^8)| ≤ 1/8 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ gain (R^8) from Real.rpow_nonneg (by positivity) _)]
    exact (sm R ⟨rp,hη⟩).1.le
  have hs := (cmp R ⟨rp,hε⟩ band hv r b).1
  obtain ⟨i,e⟩ := data.error_integral sol rp r d hn small hs
    (proj R ⟨rp,hδ⟩ band hv r d sol hn b)
  have m : rowSquare (M.seedMoment A u b) ≤ 3 * B^2 * (R^8)^4 := by
    apply (data.moment_sq sol rp r d hn stay b).trans
    have l := pow_le_pow_left₀ (M.tip b).scale.ha.le (scale_strip hc rp band hv r b).1 2
    have a := mul_le_mul_of_nonneg_left l Real.pi_pos.le
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2)
      (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by unfold B;ring)
  exact ⟨i,by linarith only [e,m]⟩

end Ricci5.Kummer.Forms.IndependentMarking
