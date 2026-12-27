import Ricci5.KummerWeightedEnergyBall
import Ricci5.KummerIndependentVolume

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Deviation of the normalized Gram matrix from its constant part.
The row lengths of the period normalizer are controlled by integrating
the diagonal lower bound over the resolved surface. -/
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


theorem axisGram_rank_one (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (A : Mat) (y : Resolved) :
    ∃ w : Period, (∀ v : Period, (w ⬝ᵥ v)^2 ≤ v ⬝ᵥ v) ∧
      ∀ i j, M.axisGram A y i j = A i ⬝ᵥ A j +
        ((M.wedgeDensity y).det - 1) * (w ⬝ᵥ A i) * (w ⬝ᵥ A j) := by
  obtain ⟨b,e⟩ := M.density_model h y
  refine ⟨unitCoord (p b),unit_projection_sq (realizes_pos h b),?_⟩
  intro i j
  rw [M.axis_gram h,e,raw_det _ (realizes_pos h b)]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,dotProduct,raw,Fin.sum_univ_three]
  norm_num
  ring

theorem normalizer_row_sq (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    (det : M.densityClose) (i : Fin 3) : A i ⬝ᵥ A i ≤ 2 := by
  obtain ⟨ig,eq⟩ := M.axis_integral h A i i
  rw [hn,Matrix.one_apply_eq] at eq
  have lo (y) : (A i ⬝ᵥ A i)/2 ≤ M.axisGram A y i i := by
    obtain ⟨w,proj,rep⟩ := M.axisGram_rank_one h A y
    rw [rep, mul_assoc,←sq]
    linarith only [proj (A i),mul_le_mul_of_nonneg_right (abs_le.mp (det y)).1
      (sq_nonneg (w ⬝ᵥ A i))]
  have t := integral_mono (integrable_const _) ig lo
  rw [integral_const,probReal_univ,one_smul,eq] at t
  linarith only [t]

theorem axisGram_deviation_sq (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    (det : M.densityClose) (i j : Fin 3) (y : Resolved) {ε : ℝ}
    (he : |(M.wedgeDensity y).det-1| ≤ ε) :
    (M.axisGram A y i j - A i ⬝ᵥ A j)^2 ≤ 4*ε*(1-(M.wedgeDensity y).det) := by
  obtain ⟨w,proj,rep⟩ := M.axisGram_rank_one h A y
  have bd (k : Fin 3) : (w ⬝ᵥ A k)^2 ≤ 2 := (proj _).trans (M.normalizer_row_sq h hn det k)
  have cross : (w ⬝ᵥ A i)^2 * (w ⬝ᵥ A j)^2 ≤ 4 := by
    simpa using mul_le_mul (bd i) (bd j) (sq_nonneg _) (by norm_num) |>.trans
      (show (2:ℝ)*2 ≤ 4 by norm_num)
  have le := (M.volume_point h y).2.1.trans (M.volume_point h y).2.2.1
  rw [rep,add_sub_cancel_left,mul_assoc,mul_pow,mul_pow]
  apply (mul_le_mul_of_nonneg_left cross (sq_nonneg _)).trans
  have ed : 1 - (M.wedgeDensity y).det ≤ ε := by linarith only [(abs_le.mp he).1]
  nlinarith only [mul_le_mul_of_nonneg_right ed (sub_nonneg.mpr le)]


end Ricci5.Kummer.Forms.IndependentMarking
