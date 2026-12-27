import Ricci5.KummerA2Cutoff

/-! # Exact cutoff values on the inner tube and its exterior -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {b : ℝ} {z y : Y}

theorem sample_shift (d : 0 < b) (e : ‖y.2‖ < 1) (z : Y) :
    ‖(z-δ b y).2-z.2‖ ≤ b := by
  simp only [Prod.snd_sub,δ,sub_right_comm z.2 _ z.2,sub_self,zero_sub,norm_neg,
    norm_smul,Real.norm_eq_abs,abs_of_pos d]
  exact mul_le_of_le_one_right d.le e.le

namespace Radius
variable {r : Radius}

theorem cutoff_inner (d : 0 < b) (e : r.ρ z.2 ≤ b) : r.χ b [] z = 1 := by
  have a (y : Y) : bump y * sample b (r.tube b) z y = bump y := by
    rcases le_or_gt 1 ‖y.2‖ with l|l
    · rw [bump_off l,zero_mul]
    have j : r.ρ (z-δ b y).2 ≤ 2*b := by
      linarith [r.lip z.2 (z-δ b y).2,sample_shift d l z]
    rw [sample,tube,ite_eq_left j,mul_one]
  simp only [χ,degree_nil,pow_zero,inv_one,one_mul,avg,jet_nil,a]
  exact div_self bump_mass.ne'

theorem cutoff_outer (d : 0 < b) (e : 3*b ≤ r.ρ z.2) : r.χ b [] z = 0 := by
  have a (y : Y) : bump y * sample b (r.tube b) z y = 0 := by
    rcases le_or_gt 1 ‖y.2‖ with l|l
    · rw [bump_off l,zero_mul]
    have h := r.lip (z-δ b y).2 z.2
    rw [norm_sub_rev] at h
    have v : ‖(z-δ b y).2-z.2‖ < b := by
      simp only [Prod.snd_sub,δ,sub_right_comm z.2 _ z.2,sub_self,zero_sub,norm_neg,
        norm_smul,Real.norm_eq_abs,abs_of_pos d]
      exact mul_lt_of_lt_one_right d l
    have j : ¬r.ρ (z-δ b y).2 ≤ 2*b := by linarith
    rw [sample,tube,ite_eq_right j,mul_zero]
  simp [χ,avg,a]
end Radius

end Ricci5.Kummer.AxisHeat
