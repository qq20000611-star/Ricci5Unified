import Ricci5.KummerB2Observation

/-! # Comparing axial scales, including the factor a/L on the mixed component -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m : ℕ} {Ω ι : Type*} {R C ν : ℝ}
    {U : Region Ω m} {a : Ω → ℝ} {s : Ω → ι → ℝ}

namespace Observation
local notation "O" => Observation U a C ι
variable {f : Observation U a C ι → X → ℝ}

variable (r : Radii a s)
include r

theorem weight_pos (ν : ℝ) (t : O) : 0 < t.weight s ν := r.pow_pos _ _ _

theorem shift_factor (t : O) (ν) :
    s t.w t.i * (t.weight s ν * t.freq) =
      (a t.w/t.L) * power a s ν t.w t.i := by
  simp only [weight,target,power,freq,Real.rpow_add (div_pos (r.pos _) (r.spos _ _)),
    Real.rpow_one]
  have h := r.spos t.w t.i
  field_simp

theorem mix_factor (t : O) (ν) :
    s t.w t.i * (t.weight s ν * t.freq ^ 3) = (a t.w/t.L) * t.rate s ν := by
  rw [show t.freq^3 = t.freq * t.freq^2 by ring,← mul_assoc (t.weight s ν),
    ← mul_assoc,shift_factor r]
  unfold rate freq
  ring

theorem lose (d : Estimate R (fun t : O => t.weight s ν * t.freq ^ 2) f) :
    Estimate R (fun t => t.rate s ν) f := by
  obtain ⟨b,h,p⟩ := r.power_le (show ν ≤ 1+ν by linarith)
  apply d.larger (fun t => mul_pos (r.pow_pos ..) (sq_pos_of_pos t.positive))
    (fun t => t.weaker r) h
  intro t
  have k := p t.w t.i
  rw [abs_of_pos (r.pow_pos ..),abs_of_pos (r.pow_pos ..)] at k
  simp only [rate,freq,weight,target,inv_pow,div_eq_mul_inv,← mul_assoc]
  exact mul_le_mul_of_nonneg_right k (inv_nonneg.mpr (sq_nonneg _))

theorem mixed (d : Estimate R (fun t : O => t.weight s ν * t.freq ^ 3) f) :
    Estimate R (fun t => t.rate s ν) (fun t x => s t.w t.i * f t x) := by
  have e := d.times (fun t => s t.w t.i) (fun _ => r.spos _ _)
  apply e.larger (fun t => mul_pos (r.spos ..) (mul_pos (r.pow_pos ..)
    (pow_pos t.positive _))) (fun t => t.weaker r) (C:=1) zero_le_one
  intro t
  rw [mix_factor r]
  exact mul_le_mul_of_nonneg_right ((div_le_one t.pos).mpr t.large) (t.weaker r).le

theorem shift (h : 0 < ν) (d : Estimate R (fun t : O => t.weight s ν * t.freq) f) :
    Uniform R (fun t x => s t.w t.i * f t x) := by
  obtain ⟨b,b₀,q⟩ := r.bounded h.le
  apply (d.times (fun t => s t.w t.i) (fun _ => r.spos _ _)).bounded
    (fun t => mul_pos (r.spos ..) (mul_pos (r.pow_pos ..) t.positive)) b₀
  intro t
  rw [shift_factor r]
  exact (mul_le_of_le_one_left (r.pow_pos _ _ _).le
    ((div_le_one t.pos).mpr t.large)).trans (q _ _)

theorem square (h : 0 < ν) (d : Estimate R
    (fun t : O => (t.weight s ν * t.freq) * (t.weight s ν * t.freq)) f) :
    Estimate R (fun t => t.rate s ν) f := by
  obtain ⟨b,b₀,q⟩ := r.bounded (show 0 ≤ 1+ν by linarith)
  apply lose r
  have p (t : O) := mul_pos (weight_pos r ν t) t.positive
  apply d.larger (fun t => mul_pos (p t) (p t))
    (fun t => mul_pos (weight_pos r ν t) (sq_pos_of_pos t.positive)) b₀
  intro t
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (q t.w t.i)
    (mul_pos (weight_pos r ν t) (sq_pos_of_pos t.positive)).le)
  unfold weight target
  exact le_of_eq (by ring)

end Observation
end Ricci5.Kummer.AxialGauge
