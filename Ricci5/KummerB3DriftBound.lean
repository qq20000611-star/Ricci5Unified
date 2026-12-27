import Ricci5.KummerB3Drift

/-! # The drift on terminal parabolic cylinders -/
noncomputable section
open Set Real
namespace Ricci5.Kummer.Projection.Drift
variable {U T α M : ℝ} {d : Axial → ℝ} (D : Drift U T α M d)
  {x : Axial} {r : ℝ} {S : Set Axial}

def factor (M α : ℝ) := 2*M + 2*M*(M+1)^α

theorem bound_set (hr : 0 < r) (hu : r ≤ 1)
    (ht : ∀ x ∈ S, x.2 ∈ Ioo U T)
    (hz : ∀ x ∈ S, |x.1| ≤ 2*r)
    (hd : ∀ x ∈ S, ∀ y ∈ S, pd x y ≤ r) :
    ParBound S r α D.anchored (factor M α*r) := by
  have hp := D.pos
  have ha := D.exponent.1
  have hb := D.exponent.2
  have hle : 2*M ≤ factor M α := le_add_of_nonneg_right (by positivity)
  constructor
  · intro x hx
    apply (D.size (ht x hx)).trans
    calc
      _ ≤ M*(2*r) := mul_le_mul_of_nonneg_left (hz _ hx) hp.le
      _ = (2*M)*r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle hr.le
  intro x hx y hy
  have H := hd _ hx _ hy
  have hi := pd_nn x y
  have q : pd x y / r ≤ 1 := (div_le_one hr).mpr H
  have h1 : pd x y ≤ r*(pd x y/r)^α := by
    rw [← div_le_iff₀' hr]
    rcases (div_nonneg hi hr.le).eq_or_lt with h|h
    · rw [← h]; positivity
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge h q hb.le
  have h2 : pd x y ≤ pd x y/r := le_div_self hi hr hu
  apply (D.osc (ht _ hx) (ht _ hy) (H.trans hu)).trans
  calc
    _ ≤ M*(r*(pd x y/r)^α) + M*((M+1)*(pd x y/r))^α*(2*r) := by
      have := hz y hy
      gcongr
    _ = (M+2*M*(M+1)^α)*r*(pd x y/r)^α := by
      rw [mul_rpow (by positivity : 0 ≤ M+1) (by positivity)]; ring
    _ ≤ _ := by
      unfold factor
      gcongr
      linarith

theorem cylinder (hx : x.2 < T) (hu : radius T x ≤ 1)
    (ht : ∀ y ∈ back x (radius T x/2), U < y.2) :
    ParBound (back x (radius T x/2)) (radius T x) α D.anchored
      (factor M α * radius T x) := by
  refine D.bound_set (radius_pos hx) hu (fun y hy =>
    ⟨ht y hy,lt_of_le_of_lt hy.1 hx⟩) (fun y hy =>
      (abs_space (T := T) (hy.1.trans hx.le)).trans
        (radius_compare hx.le (hy.1.trans hx.le) hy.2).2) ?_
  intro y hy z hz
  have h := pd_triangle y x z
  rw [pd_symm y x] at h
  linarith [hy.2,hz.2]

end Ricci5.Kummer.Projection.Drift
