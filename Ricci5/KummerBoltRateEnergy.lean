import Ricci5.KummerBoltRateRegion

/-! # A uniform bound for vectors in a metric unit ball -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltRate

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
open Kummer.PeriodFrame (magnitude)
open CapScale (dilate)
open AxialRate (velocity accel)
open CapLimit (place jac Model)
variable {V : ALE.Spin} {x y : E} {p q : C2} {Q r s t u a b M T : ℝ}
   {d : Bool} {F : Fibre} {U : Bool → J → Field} {z : Y}

theorem weight_le (m : ‖p.1‖ ≤ 1) : weight p.1 ≤ 2 := by
  rw [CapMetric.weight,Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg p.1]

theorem coefficient_le (m : ‖p.1‖ ≤ 1) (d : radiusSq p ≤ 1) : ‖coefficient p‖ ≤ 2 := by
  rw [coefficient,norm_mul,norm_mul,norm_star,Complex.norm_ofNat]
  exact (mul_le_of_le_one_right (by positivity) m).trans (by linarith [second_coord d])

variable [FlatShape]

theorem coframe (m : ‖p.1‖ ≤ 1) (d : radiusSq p ≤ 1)
    (w : ‖q.1‖ ≤ 2) (a : ‖vertical p q‖ ≤ 3) : ‖q.2‖ ≤ 7 := by
  have u := mul_le_mul (coefficient_le m d) w (norm_nonneg _) (by norm_num)
  have b : (weight p.1:ℂ) * q.2 = vertical p q - coefficient p*q.1 :=
    (add_sub_cancel_right _ _).symm
  have t := norm_sub_le (vertical p q) (coefficient p*q.1)
  rw [←b,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _)] at t
  have h : 1 ≤ weight p.1 := le_add_of_nonneg_right (Complex.normSq_nonneg _)
  linarith [le_mul_of_one_le_left (norm_nonneg q.2) h]

theorem limits (m : ‖p.1‖ ≤ 1) (l : Q ∈ Icc (1:ℝ) 2) (k : energy Q 1 p q ≤ 1) :
    ‖q.1‖ ≤ 2 ∧ ‖vertical p q‖ ≤ 3 := by
  have a := zero_lt_one.trans_le l.1
  have b := weight_pos p.1
  rw [energy,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at k
  have d := le_trans (le_add_of_nonneg_right (by positivity)) k
  have e := le_trans (le_add_of_nonneg_left (by positivity)) k
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at d e
  constructor
  · nlinarith [le_mul_of_one_le_left (sq_nonneg ‖q.1‖) l.1,weight_le m]
  nlinarith [l.2]

end Ricci5.BoltRate
