import Ricci5.KummerB3Powers

/-! # The precise spare power before interpolation between the two cylinders -/
noncomputable section
open Real Set
namespace Ricci5.Kummer.Projection.Terminal
variable (t : Terminal) {w : Scales} {ρ : ℝ}

set_option maxHeartbeats 1000000

theorem coarse (h : t.At w ρ) : w.rhs ≤ t.coeff*(ρ^t.m)^2*(1+|log w.a|) := by
  have ha := w.pos
  have hl := w.Lpos
  have hc := t.cpos
  have he := w.reg
  have hε := h.regular
  have hp := h.pos
  have hA := w.amp
  have hB := t.amp_pos
  have hu := h.upper
  have hv := t.amp_small h
  have hq : w.a/w.L ≤ 1 := (div_le_one hl).mpr w.slow
  let r := ρ^t.m
  have hr : 0 < r := rpow_pos_of_pos hp _
  have h1 : w.ε*w.a^2 ≤ t.C^3*r^2 := by
    calc
      _ ≤ t.C*(t.C*r)^2 := by gcongr
      _ = _ := by ring
  have h2 : w.ε^2*w.a^2 ≤ t.C^4*r^2 := by
    calc
      _ ≤ t.C^2*(t.C*r)^2 := by gcongr
      _ = _ := by ring
  have h3 : w.ε*w.A*w.a^2 ≤ t.C^2*t.amplitude*r^2 := by
    calc
      _ ≤ t.C*(t.amplitude*r)*(t.C*r*1) := by
        rw [sq w.a]; gcongr
        exact w.small_a
      _ = _ := by ring
  have h4 : w.A^2 ≤ t.amplitude^2*r^2 := by rw [← mul_pow]; gcongr
  have h5 : w.ε*w.a^3/w.L ≤ t.C^3*r^2 := by
    rw [show w.ε*w.a^3/w.L = w.ε*w.a^2*(w.a/w.L) by ring]
    exact (mul_le_of_le_one_right (by positivity) hq).trans h1
  have h6 : w.A*w.a/w.L ≤ t.C*t.amplitude*r^2 := by
    calc
      _ ≤ (t.amplitude*r*w.L)*(t.C*r)/w.L := by gcongr; exact t.amp_le h
      _ = _ := by field_simp
  have h7 : w.ε*w.a^4/w.L^2 ≤ t.C^3*r^2 := by
    rw [show w.ε*w.a^4/w.L^2 = w.ε*w.a^2*(w.a/w.L)^2 by ring]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hq)).trans h1
  have h8 : w.A*w.a^2/w.L^2 ≤ t.C*t.amplitude*r^2 := by
    rw [show w.A*w.a^2/w.L^2 = w.A*w.a/w.L*(w.a/w.L) by ring]
    exact (mul_le_of_le_one_right (by positivity) hq).trans h6
  have h9 : w.a^4/w.L^2 ≤ t.C^2*r^2 := by
    rw [show w.a^4/w.L^2 = w.a^2*(w.a/w.L)^2 by ring, ← mul_pow t.C]
    exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity) hq)).trans
      (by gcongr)
  rw [w.rhs_eq]
  have hs : w.ε^2*w.a^2 + w.ε*w.A*w.a^2 + w.A^2 + w.ε*w.a^3/w.L + w.A*w.a/w.L +
      w.ε*w.a^4/w.L^2 + w.A*w.a^2/w.L^2 + w.a^4/w.L^2 ≤ (t.coeff-t.C^3)*r^2 := by
    unfold coeff
    linarith only [h2,h3,h4,h5,h6,h7,h8,h9,show 0 ≤ t.C^3*r^2 by positivity]
  have hpos : 0 ≤ (t.coeff-t.C^3)*r^2 := le_trans (by positivity) hs
  have hsum := hs.trans (le_mul_of_one_le_right hpos (le_add_of_nonneg_right
    (abs_nonneg (log w.a))))
  have hlog := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1+|log w.a|)
  change _ ≤ t.coeff*r^2*_
  linarith only [hsum,hlog]

theorem rhs_power (h : t.At w ρ) : w.rhs ≤ t.bound*ρ^(t.target+t.loss) := by
  have hr := h.pos
  have k : (ρ^t.m)^2 = ρ^t.slack * ρ^(t.target+t.loss) := by
    rw [← rpow_add hr, ← rpow_mul_natCast hr.le]
    congr 1
    unfold slack target; push_cast; ring
  calc
    _ ≤ t.coeff*(ρ^t.m)^2*(1+|log w.a|) := t.coarse h
    _ = t.coeff*((1+|log w.a|)*ρ^t.slack)*ρ^(t.target+t.loss) := by rw [k]; ring
    _ ≤ t.bound*ρ^(t.target+t.loss) := by
      have := t.coeff_pos
      unfold bound
      gcongr; exact t.log_estimate h

end Ricci5.Kummer.Projection.Terminal
