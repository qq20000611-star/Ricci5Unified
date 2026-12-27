import Ricci5.KummerALEAcceleration

/-! # Square of the blow-down radius as the fixed material variable -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

def rad (b w : ℝ) := Real.sqrt (Real.sqrt (w^2+b^2))
def turn (b w : ℝ) := w/(rad b w)^2
def amp (b w : ℝ) := b/(rad b w)^4

theorem rad_sq (b w : ℝ) : (rad b w)^2 = Real.sqrt (w^2+b^2) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

theorem rad_four (b w : ℝ) : (rad b w)^4 = w^2+b^2 := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,rad_sq,Real.sq_sqrt (by positivity)]

theorem rad_pos (h : 0 < b) (w : ℝ) : 0 < rad b w := by unfold rad; positivity
theorem rad_gt (ha : 0 < a) (p : 0 < w) : a < rad (a^2) w := by
  apply lt_of_pow_lt_pow_left₀ 4 (rad_pos (sq_pos_of_pos ha) w).le
  rw [rad_four]
  linarith [sq_pos_of_pos p]

theorem turn_square (h : 0 < b) (w : ℝ) : turn b w ^ 2 = 1-b*amp b w := by
  have e : w^2 + b^2 ≠ 0 := by positivity
  unfold turn amp
  rw [div_pow,← pow_mul,show (2:ℕ)*2 = 4 by decide,rad_four]
  field_simp
  ring

theorem amp_rate {B : ℝ → ℝ} (k : HasDerivAt B d t) (h : 0 < B t) (w : ℝ) :
    HasDerivAt (fun y => amp (B y) w) (tailRate (B t) (rad (B t) w) d) t := by
  have p : w^2+B t^2 ≠ 0 := by positivity
  simp only [amp,tailRate,rad_four]
  apply (k.div ((k.pow 2).const_add _) p).congr_deriv
  norm_num
  field_simp

theorem rad_rate {B : ℝ → ℝ} (k : HasDerivAt B d t) (h : 0 < B t) (w : ℝ) :
    HasDerivAt (fun y => rad (B y) w) (amp (B t) w*d/2*rad (B t) w) t := by
  have p : w^2+B t^2 ≠ 0 := by positivity
  have q : Real.sqrt (w^2+B t^2) ≠ 0 := by positivity
  apply ((((k.pow 2).const_add (w^2)).sqrt p).sqrt q).congr_deriv
  change (↑(2:ℕ) * B t ^ (2-1) * d / (2*Real.sqrt (w^2+B t^2)) / (2*rad (B t) w)) = _
  rw [←rad_sq]
  have e := rad_pos h w
  unfold amp
  norm_num
  field_simp

end Ricci5.ALE
