import Ricci5.KummerVolumeProfile

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Both signs of the coefficient of the quartic volume defect.
The same non-degenerate neighborhood works for the square root and
the reciprocal, including in the case of zero coefficient. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry

def signedVolRoot (k t b : ℝ) := Real.sqrt (1 + k*t*b^4)

theorem signedVolRoot_arg_pos {k t b : ℝ} (ht : t ∈ closedBall (0:ℝ) (1/(64*(1+|k|))))
    (hb : b ∈ closedBall (1:ℝ) (1/2)) : 0 < 1 + k*t*b^4 := by
  rw [mem_closedBall, Real.dist_eq, sub_zero] at ht
  rw [mem_closedBall, Real.dist_eq] at hb
  have size : |b| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
  have est : |k*t*b^4| ≤ (1:ℝ)/4 := by
    rw [abs_mul,abs_mul,abs_pow]
    calc
      _ ≤ (1 + |k|) * (1/(64*(1+|k|))) * 2^4 := mul_le_mul
        (mul_le_mul (by linarith : |k| ≤ 1 + |k|) ht (abs_nonneg _) (by positivity))
        (pow_le_pow_left₀ (abs_nonneg b) size 4) (by positivity) (by positivity)
      _ = 1/4 := by field_simp; ring
  linarith [(abs_le.mp est).1]

theorem signed_profile (k : ℝ) :
    ∃ (r : ℝ) (D : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < D n) ∧ ∀ t ∈ Set.Icc (0:ℝ) r,
      ContDiffOn ℝ (⊤ : ℕ∞) (signedVolRoot k t) (ball (1:ℝ) (1/2)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun b => (signedVolRoot k t b)⁻¹) (ball (1:ℝ) (1/2)) ∧
      ∀ n, ∀ b ∈ ball (1:ℝ) (1/2),
        ‖iteratedDeriv n (signedVolRoot k t) b‖ ≤ D n ∧
        ‖iteratedDeriv n (fun z => (signedVolRoot k t z)⁻¹) b‖ ≤ D n ∧
        (n ≠ 0 → ‖iteratedDeriv n (signedVolRoot k t) b‖ ≤ D n*t ∧
          ‖iteratedDeriv n (fun z => (signedVolRoot k t z)⁻¹) b‖ ≤ D n*t) := by
  let r := 1/(64*(1+|k|))
  have hr : 0 < r := by unfold r; positivity
  have sm (t : ℝ) (ht : t ∈ closedBall (0:ℝ) r)
      (b : ℝ) (hb : b ∈ closedBall (1:ℝ) (1/2)) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => signedVolRoot k w.1 w.2) (t,b) := by
    unfold signedVolRoot
    exact ContDiffAt.sqrt (by fun_prop) (signedVolRoot_arg_pos (k:=k) ht hb).ne'
  have si (t : ℝ) (ht : t ∈ closedBall (0:ℝ) r)
      (b : ℝ) (hb : b ∈ closedBall (1:ℝ) (1/2)) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => (signedVolRoot k w.1 w.2)⁻¹) (t,b) :=
    (sm t ht b hb).inv (Real.sqrt_pos.mpr (signedVolRoot_arg_pos (k:=k) ht hb)).ne'
  choose A ha a using scalar_profile_jet_bound (f:=signedVolRoot k) hr sm
    (by ext; simp [signedVolRoot])
  choose B hB d using scalar_profile_jet_bound (f:=fun t b => (signedVolRoot k t b)⁻¹) hr si
    (by ext; simp [signedVolRoot])
  refine ⟨r,fun n => max (A n) (B n),hr,fun n => (ha n).trans_le (le_max_left _ _),?_⟩
  intro t ht
  have hit : t ∈ closedBall (0:ℝ) r := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2
  have sl (b : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (t,z)) b :=
    contDiffAt_const.prodMk contDiffAt_id
  refine ⟨fun b hb => ((sm t hit b (ball_subset_closedBall hb)).comp b (sl b)).contDiffWithinAt,
    fun b hb => ((si t hit b (ball_subset_closedBall hb)).comp b (sl b)).contDiffWithinAt,?_⟩
  intro n b hb
  obtain ⟨aa,da⟩ := a n t ht b hb
  obtain ⟨ab,db⟩ := d n t ht b hb
  exact ⟨aa.trans (le_max_left _ _),ab.trans (le_max_right _ _),fun hn =>
    ⟨(da hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1),
     (db hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.1)⟩⟩

end Ricci5.Kummer.RealGeometry
