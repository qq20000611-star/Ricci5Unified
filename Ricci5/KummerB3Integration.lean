import Ricci5.KummerB3Weights

/-! # The nine terms of (2) from the local errors and the moving phase constraint -/
noncomputable section
open Real Set MeasureTheory
namespace Ricci5.Kummer.Projection
namespace Scales
variable (w : Scales) {s : ℝ}

set_option maxHeartbeats 990000

theorem quadratic (h : s ∈ Icc w.a 1) :
    (w.H s)^2 * (w.a/s)^2 ≤ w.square*s + 2*w.mixed*w.tail s := by
  have hs := w.spos h
  have he := w.reg
  have hA := w.amp
  have hw := w.W_nn h
  have ha := w.pos
  have ht := w.tail_pos h
  have h1 : (w.R s)^2*(w.a/s)^2 ≤ w.square*s := by
    rw [show (w.R s)^2*(w.a/s)^2 = w.square*s^2 by unfold R square; field_simp]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hs.le h.2 (by decide))
      (show 0 ≤ w.square by unfold square; positivity)
  have h2 : w.R s*w.W s*(w.a/s)^2 ≤ w.ε*w.A*w.a^2*w.tail s := by
    rw [show w.R s*w.W s*(w.a/s)^2 = w.ε*w.a^2*w.W s by unfold R; field_simp]
    exact (mul_le_mul_of_nonneg_left (w.W_tail h) (by positivity : 0≤w.ε*w.a^2)).trans_eq
      (by ring)
  have h3 : (w.W s)^2*(w.a/s)^2 ≤ w.A^2*w.tail s := by
    have := w.W_le h
    have := w.pow_tail h (by decide : 1≤2)
    gcongr
  unfold H mixed
  linarith only [h1,h2,h3,show 0 ≤ w.A^2*w.tail s by positivity]

theorem axial (h : s ∈ Icc w.a 1) :
    w.H s*w.M s*(w.a/s)^2 ≤ w.first*w.tail s := by
  have hs := w.spos h
  have he := w.reg
  have hA := w.amp
  have hw := w.W_nn h
  have ha := w.pos
  have hl := w.Lpos
  calc
    _ = w.ε*w.a^3/w.L*(w.a/s)^3 + w.W s*w.a/w.L*(w.a/s)^5 := by
      unfold H R M; field_simp
    _ ≤ w.first*w.tail s := by
      unfold first
      rw [add_mul]
      have := w.pow_tail h (by decide : 1≤3)
      have := w.pow_tail h (by decide : 1≤5)
      have := w.W_le h
      gcongr

theorem acceleration (h : s ∈ Icc w.a 1) :
    w.H s*w.N s*(w.a/s)^2 ≤ w.second*w.tail s := by
  have hs := w.spos h
  have he := w.reg
  have hA := w.amp
  have hw := w.W_nn h
  have ha := w.pos
  have hl := w.Lpos
  calc
    _ = w.ε*w.a^4/w.L^2*(w.a/s)^2 + w.W s*w.a^2/w.L^2*(w.a/s)^4 := by
      unfold H R N; field_simp
    _ ≤ w.second*w.tail s := by
      unfold second
      rw [add_mul]
      have := w.pow_tail h (by decide : 1≤2)
      have := w.pow_tail h (by decide : 1≤4)
      have := w.W_le h
      gcongr

theorem phase (h : s ∈ Icc w.a 1) :
    w.W s*(s/w.L)*(w.a/s)^2 ≤ w.first*w.tail s ∧
    w.W s*(s/w.L)^2*(w.a/s)^2 ≤ w.second*w.tail s := by
  have hs := w.spos h
  have he := w.reg
  have hA := w.amp
  have hw := w.W_nn h
  have ha := w.pos
  have hl := w.Lpos
  have ht := w.tail_pos h
  constructor
  · calc
      _ = w.W s*w.a/w.L*(w.a/s) := by field_simp
      _ ≤ w.A*w.a/w.L*w.tail s := by
        have := w.ratio_tail h
        have := w.W_le h
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) ht.le
  · calc
      _ = w.W s*(w.a^2/w.L^2) := by field_simp
      _ ≤ (w.A*w.tail s)*(w.a^2/w.L^2) :=
        mul_le_mul_of_nonneg_right (w.W_tail h) (by positivity)
      _ = w.A*w.a^2/w.L^2*w.tail s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) ht.le

theorem cost_density (h : s ∈ Icc w.a 1) :
    w.cost s ≤ density w.a w.δ w.regular w.square (2*w.core) s := by
  have hs := w.spos h
  have h0 : w.R s*(w.a/s)^2 = w.regular := by unfold R regular; field_simp
  have hh : 0 ≤ w.baseline*w.tail s := mul_nonneg w.baseline_nn (w.tail_pos h).le
  rw [show w.cost s =
    ((w.remainder s + w.R s + w.W s*(s/w.L) + w.W s*(s/w.L)^2)*(w.a/s)^2)/s^4 by
      unfold cost Z; ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change _ ≤ w.regular + w.square*s + 2*w.core*w.tail s
  unfold remainder core
  linarith only [h0,hh,w.quadratic h,w.axial h,w.acceleration h,(w.phase h).1,(w.phase h).2]

theorem energy_density (h : s ∈ Icc w.a 1) :
    (w.M s/s)^2 ≤ density w.a w.δ 0 0 w.baseline s := by
  have hs := w.spos h
  have hl := w.Lpos
  rw [show (w.M s/s)^2 = w.baseline * (w.a/s)^4 /s^4 by unfold M baseline; field_simp]
  unfold density
  rw [zero_mul, zero_add, zero_add]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (w.pow_tail h (by decide)) w.baseline_nn) (by positivity)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {r f : X → ℝ} {C K : ℝ}

theorem integrate_cost (v : Shells μ r w.a C) (hK : 0 ≤ K)
    (hf : ∀ x, |f x| ≤ K*w.cost (r x)) :
    |∫ x, f x ∂μ| ≤ 2*K*C*shellConstant w.δ*w.rhs := by
  obtain ⟨hD,hE,hP⟩ := w.terms_nn
  have hi := v.integral w.δ_pos (mul_nonneg hK hD) (mul_nonneg hK hE)
    (mul_nonneg hK (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hP)) (f := f) (by
      intro x
      apply (hf x).trans
      refine (mul_le_mul_of_nonneg_left (w.cost_density (v.range x)) hK).trans_eq ?_
      unfold density; ring)
  apply hi.trans
  rw [show 2*K*C*shellConstant w.δ*w.rhs = C*shellConstant w.δ*(2*K*w.rhs) by ring]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg v.nn (shellConstant_pos w.δ_pos).le)
  unfold rhs budget
  linarith only [show 0≤K*w.regular*(1+|log w.a|) by positivity,
    show 0 ≤ K*w.square by positivity]

theorem integrate_energy (v : Shells μ r w.a C) (hK : 0 ≤ K)
    (hf : ∀ x, |f x| ≤ K*(w.M (r x)/r x)^2) :
    |∫ x, f x ∂μ| ≤ K*C*shellConstant w.δ*w.baseline := by
  have hi := v.integral w.δ_pos le_rfl le_rfl (mul_nonneg hK w.baseline_nn) (f := f) (by
    intro x
    apply (hf x).trans
    refine (mul_le_mul_of_nonneg_left (w.energy_density (v.range x)) hK).trans_eq ?_
    unfold density; ring)
  exact hi.trans_eq (by unfold budget; ring)

end Scales
end Ricci5.Kummer.Projection
