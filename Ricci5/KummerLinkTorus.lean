import Ricci5.KummerLinkBound

/-! Exact real-mode orthogonality on the two angle circles, with both periods 2π. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


abbrev Tor := ℝ × ℝ
abbrev square := az ×ˢ az
def ang (m n : ℤ) (d : ℝ) (y : Tor) := (m:ℝ)*y.1 + (n:ℝ)*y.2 + d
def waveCos (m n : ℤ) (d : ℝ) (y : Tor) := cos (ang m n d y)

theorem cos_line (k : ℤ) (hk : k ≠ 0) (d : ℝ) :
    (∫ x in az, cos (d + k*x)) = 0 := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hl : (0:ℝ) ≤ 2*π := by positivity
  have c : Continuous (fun x : ℝ => cos (d+k*x)) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl]
  have der (x : ℝ) : HasDerivAt (fun t : ℝ => sin (d+k*t) / k) (cos (d+k*x)) x := by
    convert! ((((hasDerivAt_id' x).const_mul (k:ℝ)).const_add d).sin.div_const k) using 1
    simp [h]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
    (c.intervalIntegrable _ _), sin_add_int_mul_two_pi]
  simp

theorem cos_rect (m n : ℤ) (d : ℝ) :
    (∫ y in square, waveCos m n d y) =
      if m = 0 ∧ n = 0 then (2*π)^2 * cos d else 0 := by
  have c : Continuous (waveCos m n d) := by unfold waveCos ang; fun_prop
  rw [Measure.volume_eq_prod, setIntegral_prod _ (c.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc))]
  by_cases hn : n = 0
  · subst n
    have h : 0 ≤ 2*π := by positivity
    simp only [waveCos, ang, Int.cast_zero, zero_mul, add_zero, setIntegral_const,
      volume_real_Icc, sub_zero, max_eq_left h, smul_eq_mul, integral_const_mul]
    by_cases hm : m = 0
    · subst m
      simp [volume_real_Icc, max_eq_left h]
      ring
    · simp only [hm, false_and, ite_false]
      simp_rw [add_comm ((m:ℝ)*_ : ℝ) d]
      rw [cos_line m hm d, mul_zero]
  · simp only [hn, and_false, ite_false]
    have z (p : ℝ) : (∫ q in az, waveCos m n d (p,q)) = 0 := by
      convert! cos_line n hn (m*p+d) using 1
      congr 1
      ext q
      unfold waveCos ang
      congr 1
      ring
    simp [z]

theorem cos_pair (m n k l : ℤ) (d e : ℝ) :
    2 * (∫ y in square, waveCos m n d y * waveCos k l e y) =
      (if m-k = 0 ∧ n-l = 0 then (2*π)^2 * cos (d-e) else 0) +
      (if m+k = 0 ∧ n+l = 0 then (2*π)^2 * cos (d+e) else 0) := by
  have hi (u v : ℤ) (r : ℝ) : IntegrableOn (waveCos u v r) square := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    unfold waveCos ang
    fun_prop
  rw [← cos_rect, ← cos_rect, ← integral_add (hi _ _ _) (hi _ _ _), ← integral_const_mul]
  apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro y _
  unfold waveCos ang
  dsimp only
  rw [← mul_assoc, two_mul_cos_mul_cos]
  push_cast
  congr 2 <;> ring


end Ricci5.EguchiHanson.Link.Mode
