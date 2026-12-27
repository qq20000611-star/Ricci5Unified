import Ricci5.KummerA7Optimum

/-! # Countable positive domination with a time-dependent slice measure -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A7

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
  {A B C h : ℝ} {K f : X → ℝ}

/-- This comparison does not turn a divergent sum of real numbers into zero. -/
def Covers (μ : Measure X) (f : X → ℝ) (F : ι → X → ℝ) : Prop :=
  ∀ᵐ y ∂μ, ENNReal.ofReal (f y) ≤ ∑' j, ENNReal.ofReal (F j y)

theorem Covers.multiply {F : ι → X → ℝ} (u : Covers μ f F)
    (k : ∀ᵐ y ∂μ, 0 ≤ K y) : Covers μ (fun y => K y*f y) (fun j y => K y*F j y) := by
  filter_upwards [u,k] with y e d
  simp only [ENNReal.ofReal_mul d,ENNReal.tsum_mul_left]
  exact mul_le_mul_right e _

theorem Covers.integral [Countable ι] {F : ι → X → ℝ} (u : Covers μ f F)
    (p : ∀ᵐ y ∂μ, 0 ≤ f y) (i : ∀ j, Integrable (F j) μ)
    (q : ∀ j, ∀ᵐ y ∂μ, 0 ≤ F j y) {L : ι → ℝ} (v : ∀ j, (∫ y, F j y ∂μ) ≤ L j) :
    ENNReal.ofReal (∫ y, f y ∂μ) ≤ ∑' j, ENNReal.ofReal (L j) := by
  by_cases g : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal g p]
    refine (lintegral_mono_ae u).trans ?_
    rw [lintegral_tsum (fun j => (i j).aemeasurable.ennreal_ofReal)]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [←ofReal_integral_eq_lintegral_ofReal (i j) (q j)]
    exact ENNReal.ofReal_le_ofReal (v j)
  rw [integral_undef g, ENNReal.ofReal_zero]
  exact zero_le

/-- Nonnegative L¹ and L∞ budgets at a given time. -/
structure Budget (μ : Measure X) (f : X → ℝ) (A B : ℝ) : Prop where
  int : Integrable f μ
  range : ∀ᵐ y ∂μ, 0 ≤ f y ∧ f y ≤ A
  mass : (∫ y, f y ∂μ) ≤ B

theorem Budget.apply (e : Budget μ f A B) (c : 0 ≤ C) (d : 0 < h)
    (g : Integrable K μ) (m : (∫ y, K y ∂μ) = 1)
    (k : ∀ᵐ y ∂μ, 0 ≤ K y ∧ K y ≤ C*h^(-(5/2):ℝ)) :
    Integrable (fun y => K y*f y) μ ∧ (∀ᵐ y ∂μ, 0 ≤ K y*f y) ∧
    (∫ y, K y*f y ∂μ) ≤ lag A (C*B) h := by
  have j : ∀ᵐ y ∂μ, 0 ≤ K y*f y :=
    (k.and e.range).mono fun _ v => mul_nonneg v.1.1 v.2.1
  have q : ∀ᵐ y ∂μ, K y*f y ≤ K y*A :=
    (k.and e.range).mono fun _ v => mul_le_mul_of_nonneg_left v.2.2 v.1.1
  have i : Integrable (fun y => K y*f y) μ :=
    (g.mul_const A).mono' (g.aestronglyMeasurable.mul e.int.aestronglyMeasurable)
      ((q.and j).mono fun _ v => (Real.norm_of_nonneg v.2).le.trans v.1)
  refine ⟨i,j,le_min ?_ ?_⟩
  · refine (integral_mono_ae i (g.mul_const A) q).trans_eq ?_
    rw [integral_mul_const,m,one_mul]
  · have l := integral_mono_ae i (e.int.const_mul (C*h^(-(5/2):ℝ)))
      ((k.and e.range).mono fun y v => mul_le_mul_of_nonneg_right v.1.2 v.2.1)
    rw [integral_const_mul] at l
    rw [abs_of_pos d,mul_right_comm C]
    exact l.trans (mul_le_mul_of_nonneg_left e.mass (by positivity))

end Ricci5.A7
