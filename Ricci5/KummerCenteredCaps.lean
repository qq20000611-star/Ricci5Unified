import Ricci5.KummerPrescribedGram
import Mathlib.Analysis.Calculus.Deriv.Slope

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Decompose the normalized defect into scalar profiles of zero mean.
Their L¹ bounds are independent of all the gluing parameters. -/
noncomputable section
open Set Filter Topology MeasureTheory Matrix
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def capMass (P : BackgroundScale) (b : Tip) (y : Resolved) :=
  -localDefect P b y / (Real.pi * P.a^2)^2

def centeredCap (P : BackgroundScale) (b : Tip) (y : Resolved) :=
  1/2 - capMass P b y

theorem capMass_nonneg (P : BackgroundScale) (b : Tip) (y : Resolved) :
    0 ≤ capMass P b y := by
  have anti : Antitone Radial.cutoff := fun _ _ hx =>
    sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_right hx 1)) 1
  have le (x : ℝ) : Radial.density P.a P.S x ≤ 1 := by
    rcases lt_or_ge x P.S with hx | hx
    · exact (Radial.inner_model P.a P.hS hx).2.le
    have hs := P.hS
    have hp := hs.trans_le hx
    rw [Radial.density]
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) anti.deriv_nonpos)
  apply div_nonneg _ (sq_nonneg _)
  apply neg_nonneg.mpr
  unfold localDefect
  split
  · exact sub_nonpos.mpr (le _)
  · exact le_rfl

theorem capMass_integral (P : BackgroundScale) (b : Tip) :
    Integrable (capMass P b) flatMeasure ∧
    (∫ y, capMass P b y ∂flatMeasure) = 1/2 := by
  refine ⟨(local_integral P b).1.neg.div_const _,?_⟩
  unfold capMass
  rw [integral_div,integral_neg,(local_integral P b).2]
  have ap := P.ha
  field_simp

theorem centered_integral (P : BackgroundScale) (b : Tip) :
    Integrable (centeredCap P b) flatMeasure ∧
    (∫ y, centeredCap P b y ∂flatMeasure) = 0 ∧
    (∫ y, |centeredCap P b y| ∂flatMeasure) ≤ 1 := by
  obtain ⟨hi,he⟩ := capMass_integral P b
  have i : Integrable (centeredCap P b) flatMeasure := (integrable_const _).sub hi
  refine ⟨i,?_,?_⟩
  · simp only [centeredCap,integral_sub (integrable_const _) hi,he,integral_const,
      probReal_univ,one_smul,sub_self]
  · have e (y) : |centeredCap P b y| ≤ 1/2 + capMass P b y := by
      unfold centeredCap
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (capMass_nonneg P b y)]; norm_num)
    refine (integral_mono i.abs ((integrable_const _).add hi) e).trans_eq ?_
    simp only [Pi.add_apply,integral_add (integrable_const _) hi,integral_const,he,
      probReal_univ,one_smul]
    norm_num

theorem centered_wedge (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (y : Resolved) :
    M.wedgeDensity y - intersection p =
      ∑ b, centeredCap (M.tip b).scale b y • vecMulVec (p b) (p b) := by
  ext i j
  rw [Matrix.sub_apply,wedgeDensity,M.frame_sum h _ (M.atlas.frame_active y)]
  simp only [intersection,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    Finset.sum_div]
  rw [add_sub_sub_cancel,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold centeredCap capMass unitCoord
  rw [← (h b).2.1]
  have a := (M.tip b).scale.ha
  field_simp
  ring

theorem centered_axis (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {A : Mat} (ha : A * intersection p * Aᵀ = 1) (y : Resolved) :
    M.axisGram A y - 1 =
      ∑ b, centeredCap (M.tip b).scale b y • vecMulVec (A *ᵥ p b) (A *ᵥ p b) := by
  rw [M.axis_gram h,←ha,←sub_mul,←mul_sub,M.centered_wedge h]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

end Ricci5.Kummer.Forms.IndependentMarking
