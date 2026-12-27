import Ricci5.KummerBarrierRadius

/-! # The same cap radius works along the entire input ball -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Barrier

open Ricci5.Kummer Ricci5.Kummer.CanonicalForm Ricci5.Kummer.CapMetric
open Ricci5.Kummer.EHMaximum Ricci5.Kummer.CapMetric.LineJet
variable {a b x y s : ℝ} {p v : C2}

variable [FlatShape]

theorem comparable_Q (h : 0 < b) (l : b/2 ≤ a) (p : C2) :
    radius b p^2 ≤ 4 * Q a p := by
  have z : 0 < a := (half_pos h).trans_le l
  have w := arg_pos z p
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (by norm_num) (Q_pos z p).le)
  rw [←pow_mul,show (2:ℕ)*2=4 by decide,radius_fourth h,mul_pow,Q,Real.sq_sqrt w.le]
  have v := pow_le_pow_left₀ h.le (show b ≤ 2*a by linarith) 4
  linarith [fibreSquare_nonneg p]

theorem lap_moving (h : 0 < b) (l : b/2 ≤ a) (p : C2) :
    1/(4*radius b p) ≤ lap a (radius b) p := by
  have r := radius_pos h p
  have q := Q_pos ((half_pos h).trans_le l) p
  have e := radius_fourth h p
  have w := comparable_Q h l p
  change _ ≤ lap a ((fun t => root (b^4+t)) ∘ fibreSquare) p
  rw [lap_chain (translated b (arg_pos h p))]
  change _ ≤ 1/(4*radius b p^3)*_ + -3/(16*radius b p^7)*_
  have j : 0 ≤ 8*fibreSquare p/Q a p := by have := fibreSquare_nonneg p; positivity
  apply le_trans (b:=1/(4*radius b p^3)*(16*Q a p) +
    -3/(16*radius b p^7)*(16*Q a p*fibreSquare p)) _ (add_le_add
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right j) (by positivity)) le_rfl)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right w (pow_nonneg r.le 4),
    mul_le_mul_of_nonneg_left (show fibreSquare p ≤ radius b p ^ 4 from
      by rw [e]; exact le_add_of_nonneg_left (by positivity)) q.le]

end Ricci5.Barrier
