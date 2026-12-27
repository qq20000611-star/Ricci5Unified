import Ricci5.KummerPrescribedEnergyContraction

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Weighted pointwise control of the actual normalized period defect.
The change of constant matrix is bounded by the integral of the rank-one defect. -/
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

open RealGeometry.GaugeWeight (radiusAt radius_lower radius_upper)

theorem axisGram_deviation (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    (det : M.densityClose) (i j : Fin 3) (y : Resolved) :
    |M.axisGram A y i j - A i ⬝ᵥ A j| ≤ 2*(1-(M.wedgeDensity y).det) := by
  have le := (M.volume_point h y).2.1.trans (M.volume_point h y).2.2.1
  have b := M.axisGram_deviation_sq h hn det i j y (le_refl _)
  rw [abs_of_nonpos (sub_nonpos.mpr le)] at b
  apply le_of_sq_le_sq _ (by linarith)
  rw [sq_abs]
  linarith only [b]

theorem axisGram_centered_bound (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    (det : M.densityClose) (i j : Fin 3) (y : Resolved) :
    |M.axisGram A y i j - (1:Mat) i j| ≤
      2*(1-(M.wedgeDensity y).det) + ∑ b, magnitude (p b)^2 := by
  let c := A i ⬝ᵥ A j
  obtain ⟨ig,eq⟩ := M.axis_integral h A i j
  obtain ⟨im,em⟩ := M.det_integral h
  have z : |(1:Mat) i j - c| ≤ ∑ b, magnitude (p b)^2 := by
    have maj : |∫ x, M.axisGram A x i j - c ∂flatMeasure| ≤
        ∫ x, 2*(1-(M.wedgeDensity x).det) ∂flatMeasure := by
      apply (abs_integral_le_integral_abs).trans
      exact integral_mono (ig.sub (integrable_const c)).abs
        (((integrable_const _).sub im).const_mul _) (M.axisGram_deviation h hn det i j)
    rw [integral_sub ig (integrable_const _),eq,hn,integral_const_mul,
      integral_sub (integrable_const _) im,em] at maj
    simp only [integral_const,probReal_univ,one_smul] at maj
    linarith only [maj]
  rw [abs_sub_comm] at z
  exact (abs_sub_le _ c _).trans (add_le_add (M.axisGram_deviation h hn det i j y) z)

theorem uniform_weighted_axis (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ R ∈ Ioc (0:ℝ) 1, ∀ (p u : Labels) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → M.densityClose →
      ∀ (A : Mat), A * intersection (relativePeriod (R^8) p u) * Aᵀ = 1 →
      ∀ y i j, physicalWeight (R^8) y * |M.axisGram A y i j - (1:Mat) i j| ≤
        B * errorSize (R^8) := by
  obtain ⟨D,dp,upper⟩ := radius_upper
  obtain ⟨H,hp,get⟩ := determinant_error C
  let J := (Fintype.card Tip:ℝ)*C ^ 2
  have jp : 0 ≤ J := by unfold J; positivity
  refine ⟨2*H + D^(5/4:ℝ)*J,by positivity,?_⟩
  intro R hr p u s M h hm det A hn y i j
  have ap : 0 < R^8 := pow_pos hr.1 _
  have al : R^8 ≤ 1 := pow_le_one₀ hr.1.le hr.2
  have small : R^32 ≤ errorSize (R^8) := by
    have le := Real.rpow_le_rpow_of_exponent_ge ap al (by norm_num : (117/32:ℝ) ≤ 4)
    norm_cast at le
    unfold errorSize
    apply le_trans _ le
    exact le_of_eq (by ring)
  have wp := physicalWeight_pos ap y
  have wu : physicalWeight (R^8) y ≤ D^(5/4:ℝ) :=
    Real.rpow_le_rpow (ap.trans_le (radius_lower ap y)).le (upper ap al y) (by norm_num)
  have mass := (relative_period_mass hr.1 hm).trans (mul_le_mul_of_nonneg_left small jp)
  have le := (M.volume_point h y).2.1.trans (M.volume_point h y).2.2.1
  have defc : physicalWeight (R^8) y * (1-(M.wedgeDensity y).det) ≤ H*errorSize (R^8) := by
    have b := (get R hr p u s M h hm y).2.2
    rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr le)] at b
  apply (mul_le_mul_of_nonneg_left (M.axisGram_centered_bound h hn det i j y) wp.le).trans
  have hi := mul_le_mul wu mass (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Real.rpow_pos_of_pos dp (5/4:ℝ)).le
  linarith only [hi,defc]


end Ricci5.Kummer.Forms.IndependentMarking
