import Ricci5.KummerLocalCoordsCausal

/-! # The cost of a short time cutoff in the parabolic Hölder norm -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.LocalCoords

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {b : Ix → Field} {r : ℝ} {φ : Ix → Field}

def ramp (t r : ℝ) (z : Y) := min (max (2*(z.1-t)/r^2) 0) 1

theorem ramp_range (t r : ℝ) (z : Y) : |ramp t r z| ≤ 1 := by
  unfold ramp
  rw [abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
  exact min_le_right _ _

theorem ramp_off (h : z ∈ slab t) (r : ℝ) : ramp t r z = 0 := by
  have b := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2 by norm_num) (sub_nonpos.mpr h.2))
    (sq_nonneg r)
  rw [ramp,max_eq_right b,min_eq_left zero_le_one]

theorem ramp_on (p : 0 < r) :
    ∀ᶠ y in 𝓝 z, ramp (z.1-r^2) r y = 1 := by
  filter_upwards [continuousAt_fst (lt_mem_nhds
    (show z.1-r^2/2 < z.1 by linarith [sq_pos_of_pos p]))] with y h
  have b : z.1-r^2/2 < y.1 := h
  exact min_eq_right (le_max_of_le_left ((le_div_iff₀ (by positivity : 0 < r^2)).mpr (by linarith)))

theorem ramp_lip (t r : ℝ) (x y : Y) :
    |ramp t r y-ramp t r x| ≤ 2 * |y.1-x.1| / r^2 := by
  unfold ramp
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)]
  refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
  rw [←sub_div,←mul_sub,sub_sub_sub_cancel_right,abs_div,abs_mul,abs_of_nonneg (sq_nonneg r)]
  norm_num

theorem ramp_osc (t : ℝ) (p : 0 < r) (u : r ≤ 1) (k : Fraction α) :
    Osc (slab T) (ramp t r) α (2/r) := by
  intro x l y m s w a
  rcases le_total s r with b|b
  · have v := (Real.rpow_one s).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge w (b.trans u)
      k.lt.le)
    apply (ramp_lip t r x y).trans
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) p]
    have d : |y.1-x.1| ≤ s^α*r :=
      a.time.trans (by rw [sq]; exact mul_le_mul v b w.le (by positivity))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2))
      p.le).trans_eq (by ring)
  have d := (Real.rpow_one r).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge p u k.lt.le)
  apply (abs_sub _ _).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  nlinarith [ramp_range t r x,ramp_range t r y,d.trans (Real.rpow_le_rpow p.le b k.pos.le)]

end Ricci5.LocalCoords
