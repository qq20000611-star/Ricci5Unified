import Ricci5.KummerSignedProfile

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A fixed positive change of target volume multiplies each derivative
by a constant, and the derivatives of the reciprocal by its inverse. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry

def targetVolRoot (c k t b : ℝ) := c * signedVolRoot k t b

theorem target_profile (c k : ℝ) (hc : 0 < c) :
    ∃ (r : ℝ) (D : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < D n) ∧ ∀ t ∈ Set.Icc (0:ℝ) r,
      ContDiffOn ℝ (⊤ : ℕ∞) (targetVolRoot c k t) (ball (1:ℝ) (1/2)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun b => (targetVolRoot c k t b)⁻¹) (ball (1:ℝ) (1/2)) ∧
      ∀ n, ∀ b ∈ ball (1:ℝ) (1/2),
        ‖iteratedDeriv n (targetVolRoot c k t) b‖ ≤ D n ∧
        ‖iteratedDeriv n (fun z => (targetVolRoot c k t z)⁻¹) b‖ ≤ D n ∧
        (n ≠ 0 → ‖iteratedDeriv n (targetVolRoot c k t) b‖ ≤ D n*t ∧
          ‖iteratedDeriv n (fun z => (targetVolRoot c k t z)⁻¹) b‖ ≤ D n*t) := by
  obtain ⟨r,D,hr,hD,profile⟩ := signed_profile k
  let A := max c c⁻¹
  have pos : 0 < A := hc.trans_le (le_max_left _ _)
  have left : ‖c‖ ≤ A := by rw [Real.norm_eq_abs, abs_of_pos hc]; exact le_max_left _ _
  have right : ‖c⁻¹‖ ≤ A := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    exact le_max_right _ _
  refine ⟨r,fun n => A*D n,hr,fun n => mul_pos pos (hD n),?_⟩
  intro t ht
  obtain ⟨sm,si,bound⟩ := profile t ht
  have inv : (fun b => (targetVolRoot c k t b)⁻¹) =
      (fun b => c⁻¹ * (signedVolRoot k t b)⁻¹) := by
    funext b
    rw [targetVolRoot,mul_inv]
  rw [inv, show targetVolRoot c k t = (fun b => c * signedVolRoot k t b) from rfl]
  refine ⟨contDiffOn_const.mul sm,contDiffOn_const.mul si,?_⟩
  intro n b hb
  obtain ⟨h,i,d⟩ := bound n b hb
  rw [iteratedDeriv_const_mul_field c (signedVolRoot k t),
    iteratedDeriv_const_mul_field c⁻¹ (fun z => (signedVolRoot k t z)⁻¹),
    norm_mul,norm_mul]
  refine ⟨mul_le_mul left h (norm_nonneg _) pos.le,
    mul_le_mul right i (norm_nonneg _) pos.le,?_⟩
  intro hn
  rw [mul_assoc]
  exact ⟨mul_le_mul left (d hn).1 (norm_nonneg _) pos.le,
    mul_le_mul right (d hn).2 (norm_nonneg _) pos.le⟩

end Ricci5.Kummer.RealGeometry
