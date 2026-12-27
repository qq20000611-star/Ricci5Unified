import Ricci5.KummerA4Normalized

/-! # Uniform amplitude comparison, including the endpoint order m = 2 -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

variable {d : Data p hz} {e : Errors p (.pair z hz)}

def ratio (p : Params) (C r : ℝ) := Real.sqrt (2*C) * 3^(p.m-2) / r

theorem ratio_pos (p : Params) (i : 0 < C) (j : 0 < r) : 0 < ratio p C r := by
  unfold ratio; positivity

theorem Bounds.ratio_estimate (b : Bounds d C) (k : 0 < r) (h : d.Ready t)
    (a : 0 < A) (w : ‖e‖ ≤ d.ε*A) (x : ℝ) :
    halfScale (corrected A e) (t,x) ≤ ratio p C r * Real.sqrt A * scale p z r (t,x) := by
  have i : (t,x) ∈ p.strip := h.mem
  have y := σ_pos z (u:=(t,x)) h.time
  have c := b.pos
  have g := (b.here h (relative_bound a w) x).nat (cyl_self i (mul_pos p.aperture.1 y))
  rw [halfScale,mag_correct a,Real.sqrt_mul a.le,scale_eq z r i]
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt g.1) (Real.sqrt_nonneg A)).trans
  rw [Real.sqrt_mul (by positivity),sqrt_n p y.le,←pow_sub_mul_pow (σ p z (t,x)) p.order]
  have v := pow_le_pow_left₀ y.le (σ_bound z i h.small) (p.m-2)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v
    (sq_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans_eq (by
      unfold ratio; field_simp)

theorem Bounds.small_amplitude (b : Bounds d C) (k : 0 < r) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ t, d.Ready t → ∀ A, 0 < A → A ≤ A₀ →
      ∀ e : Errors p (.pair z hz), ‖e‖ ≤ d.ε*A → ∀ x,
        halfScale (corrected A e) (t,x) ≤ scale p z r (t,x) := by
  have i := ratio_pos p b.pos k
  refine ⟨(ratio p C r)⁻¹ ^ 2,by positivity,fun t h A j l e w x => ?_⟩
  have s := Real.sqrt_le_iff.mpr ⟨(inv_pos.mpr i).le,l⟩
  have g := mul_le_mul_of_nonneg_left s i.le
  rw [mul_inv_cancel₀ i.ne'] at g
  exact (b.ratio_estimate k h j w x).trans (mul_le_of_le_one_left
    (scale_pos z k (u:=(t,x)) h.time).le g)

end Mirror

end Ricci5.Kummer.Terminal
