import Ricci5.KummerALESpinCover
import Ricci5.KummerAnnularInterior

/-! # Smooth division by the fourth power of relative scale on the end -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate Quaternion
variable {p y j : C2} {c e : ℂ} {side : Bool}

open Kummer.Forms
variable {ε : ℝ}

def root (ε w : ℝ) := Real.sqrt (w^2+ε)
def deficit (ε w : ℝ) := 1/(root ε w * (root ε w+w))
def surplus (ε w : ℝ) := 1/(w*(root ε w+w))

theorem root_pos (j : 0 ≤ ε) (h : 0 < w) : 0 < root ε w :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos h) j)

theorem root_identity (j : 0 ≤ ε) (h : 0 < w) :
    root ε w - w = ε / (root ε w + w) := by
  apply (eq_div_iff (add_pos (root_pos j h) h).ne').mpr
  unfold root
  nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg w) j)]

theorem ratios (j : 0 ≤ ε) (h : 0 < w) :
    root ε w / w = 1+ε*surplus ε w ∧
    w / root ε w = 1-ε*deficit ε w := by
  have r := root_identity j h
  have k := root_pos j h
  unfold deficit surplus
  constructor
  · rw [div_eq_iff h.ne']
    field_simp at r ⊢
    linarith
  · rw [div_eq_iff k.ne']
    field_simp at r ⊢
    linarith

theorem rescale_end (hr : 0 < r) (b w : ℝ) :
    rad b (r^2*w)^2 = r^2*root (b^2/r^4) w := by
  rw [rad_sq,root]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem loss_eq (hr : 0 < r) (hw : 0 < w) (b : ℝ) :
    loss b (r^2*w) = b^2/r^4 * deficit (b^2/r^4) w := by
  rw [loss,turn,rescale_end hr,mul_div_mul_left _ _ (by positivity),
    (ratios (by positivity) hw).2,sub_sub_cancel]

theorem loss_range (hw : 0 < w) (b : ℝ) :
    loss b w ∈ Icc 0 (b^2/(2*w^2)) := by
  have q : w ≤ root (b^2) w := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have e := loss_eq zero_lt_one hw b
  simp only [one_pow,one_mul,div_one] at e
  rw [e,deficit,←mul_div_assoc,mul_one]
  have := hw.trans_le q
  refine ⟨by positivity,div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_⟩
  nlinarith

end Ricci5.ALE
