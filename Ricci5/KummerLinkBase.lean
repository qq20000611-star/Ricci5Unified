import Ricci5.KummerLinkFibre

/-! Two-sided bounds for all fibre-invariant sectors, including the doubly invariant case. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


theorem lower_integral (b : Data) (m : ℝ) (hf : Finite b m 0) :
    -(∫ x in polar, eng b m 0 x) ≤ ∫ x in polar, hel b m 0 x := by
  have h := comparison (hf.int.add (hel_int b m 0)) (b.cc.mul (horiz_cont b)).neg (by
    simp [horiz_zero b (x := π) (by simp), horiz_zero b (x := 0) (by simp)]) (by
      intro x hx
      have hi : x ∈ polar := Ioo_subset_Icc_self hx
      exact ⟨_, ((b.dc x hi).mul (horiz_deriv b hi)).neg,
        base_lower _ _ _ _ _ _ _ _ (sin_pos_of_pos_of_lt_pi hx.1 hx.2)⟩)
  simp only [Pi.add_apply] at h
  rw [integral_add hf.int (hel_int b m 0)] at h
  linarith

theorem upper_integral (b : Data) (m : ℝ) (hf : Finite b m 0) (hm : 1 ≤ m^2) :
    (∫ x in polar, hel b m 0 x) ≤ ∫ x in polar, eng b m 0 x := by
  have hc (x) (hx : x ∈ ({0,π} : Set ℝ)) : b.C x = 0 := by
    have h := hf.poleX x hx
    simp only [first, X, zero_mul, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by intro e; norm_num [e] at hm)
  have h := comparison (hf.int.sub (hel_int b m 0)) (b.cc.mul b.cp) (by
    simp [hc π (by simp), hc 0 (by simp)]) (by
      intro x hx
      have hi : x ∈ polar := Ioo_subset_Icc_self hx
      exact ⟨_, (b.dc x hi).mul (b.dp x hi),
        base_upper _ _ _ _ _ _ _ _ (sin_pos_of_pos_of_lt_pi hx.1 hx.2)
          (sin_sq_add_cos_sq x) hm⟩)
  simp only [Pi.sub_apply] at h
  rw [integral_sub hf.int (hel_int b m 0)] at h
  exact sub_nonneg.mp h

theorem invariant_integral (b : Data) (hf : Finite b 0 0) :
    (∫ x in polar, hel b 0 0 x) ≤ ∫ x in polar, eng b 0 0 x := by
  have h := comparison (hf.int.sub (hel_int b 0 0))
    ((pole_cont b hf).sub (b.cc.mul (horiz_cont b))) (by
      simp [poleTerm, horiz_zero b (x := π) (by simp), horiz_zero b (x := 0) (by simp)]) (by
        intro x hx
        have hi : x ∈ polar := Ioo_subset_Icc_self hx
        have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
        have dq := horiz_deriv b hi
        have dd := (((hasDerivAt_cos x).mul (dq.pow 2)).div
          ((hasDerivAt_sin x).pow 2) (pow_ne_zero 2 hs.ne')).sub ((b.dc x hi).mul dq)
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.mul_apply] at dd
        exact ⟨_, dd, invariant_upper _ _ _ _ _ _ _ hs (horiz b x) (horizD b x) rfl rfl⟩)
  simp only [Pi.sub_apply] at h
  rw [integral_sub hf.int (hel_int b 0 0)] at h
  exact sub_nonneg.mp h


end Ricci5.EguchiHanson.Link.Mode
