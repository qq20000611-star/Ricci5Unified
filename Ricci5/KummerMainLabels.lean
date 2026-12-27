import Ricci5.KummerMainPhysical
import Ricci5.KummerPeriodRelabel

/-! # One simultaneous period perturbation at all sixteen tips -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

open PeriodChart

variable {E : Triple} {δ : ℝ}

def labels (s : Setup) (l : ℝ) (E : Triple) (u : Point) : Labels :=
  fun _ => s.period l E u

def coordinate (s : Setup) (l : ℝ) (E : Triple) (u : Point) : Labels :=
  (s.ref l u^2)⁻¹ • (s.labels l E u - s.labels l 0 u)

theorem center (s : Setup) (l : ℝ) (u : Point) (i : Tip) :
    magnitude (s.labels l 0 u i) = s.ref l u^2 := by
  rw [reference_sq]
  simp [magnitude,horizontal,labels,period,field,initial,mag]

theorem displace (s : Setup) (l : ℝ) (E : Triple) (u : Point) (i : Tip) (j : Fin 3) :
    (s.labels l E u - s.labels l 0 u) i j = E j .v u := by
  simp [labels,period,field]

theorem reconstruct (h : u ∈ s.domain) (a : 0 < l) (E : Triple) :
    s.labels l 0 u + s.ref l u ^ 2 • s.coordinate l E u = s.labels l E u := by
  rw [coordinate,smul_inv_smul₀ (sq_pos_of_pos (ref_pos h a)).ne',add_sub_cancel]

theorem radial (s : Setup) (l : ℝ) (E : Triple) (u : Point) (δ : ℝ) :
    s.coordinate l (δ • E) u = δ • s.coordinate l E u := by
  ext i j
  simp only [coordinate,Pi.smul_apply,displace,smul_eq_mul]
  ring

theorem coordinate_bound (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    ‖s.coordinate l E u‖ ≤ 1/16 := by
  have q := sq_pos_of_pos (ref_pos h a)
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)).mpr
  intro j
  simp only [coordinate,Pi.smul_apply,displace,smul_eq_mul,Real.norm_eq_abs]
  rw [abs_mul,abs_of_pos (inv_pos.mpr q),← div_eq_inv_mul]
  exact (div_le_iff₀ q).mpr (by linarith only [(b j).cost h a])

theorem inside (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) (z : 0 < δ) :
    s.coordinate l (min 1 δ • E) u ∈ Metric.ball 0 δ := by
  rw [Metric.mem_ball,dist_zero_right,radial,norm_smul,Real.norm_eq_abs,
    abs_of_pos (lt_min zero_lt_one z)]
  have t := mul_le_mul (min_le_right 1 δ) (coordinate_bound h a b) (norm_nonneg _) z.le
  linarith

end Setup

end Ricci5.Kummer.Main
