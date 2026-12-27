import Ricci5.KummerBarrierChain

/-! # A bounded radial correction with a singular positive Laplacian -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Barrier

open Ricci5.Kummer Ricci5.Kummer.CanonicalForm Ricci5.Kummer.CapMetric
open Ricci5.Kummer.EHMaximum Ricci5.Kummer.CapMetric.LineJet
variable {a b x y s : ℝ} {p v : C2}

def radius (a : ℝ) (p : C2) := root (a^4+fibreSquare p)

variable [FlatShape]

theorem arg_pos (h : 0 < a) (p : C2) : 0 < a^4+fibreSquare p :=
  add_pos_of_pos_of_nonneg (pow_pos h _) (fibreSquare_nonneg _)

theorem radius_pos (h : 0 < a) (p : C2) : 0 < radius a p := root_pos (arg_pos h _)
theorem radius_fourth (h : 0 < a) (p : C2) : radius a p^4 = a^4 + fibreSquare p :=
  root_fourth (arg_pos h p).le

theorem radius_ge (h : 0 < a) (p : C2) : a ≤ radius a p := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (radius_pos h p).le
  rw [radius_fourth h]
  exact le_add_of_nonneg_right (fibreSquare_nonneg p)

theorem radius_change (a : ℝ) (h : p.1 ≠ 0) :
    radius a (affineChange p) = radius a p := by rw [radius,fibreSquare_change h]; rfl

theorem radius_smooth (h : 0 < a) : ContDiff ℝ 2 (radius a) := by
  have d : ContDiff ℝ 2 (fun p => a^4 + fibreSquare p) :=
    contDiff_const.add fibreSquare_smooth
  exact (d.sqrt (fun p => (arg_pos h p).ne')).sqrt
    (fun p => (Real.sqrt_pos.mpr (arg_pos h p)).ne')

theorem lap_radius (h : 0 < a) (p : C2) :
    lap a (radius a) p = 3/radius a p + a^4/(radius a p)^5 := by
  have v : Q a p = radius a p^2 := (root_sq _).symm
  have r := radius_pos h p
  have q := radius_fourth h p
  change lap a ((fun t => root (a^4+t)) ∘ fibreSquare) p = _
  rw [lap_chain (translated a (arg_pos h p)),v]
  change 1/(4*radius a p^3) * _ + -3/(16*radius a p^7) * _ = _
  field_simp
  linear_combination 4*q

theorem strict_lap (h : 0 < a) (p : C2) : 3/radius a p ≤ lap a (radius a) p := by
  rw [lap_radius h]
  exact le_add_of_nonneg_right (div_nonneg (by positivity) (pow_nonneg (radius_pos h p).le _))

end Ricci5.Barrier
