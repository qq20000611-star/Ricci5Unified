import Ricci5.KummerALEAffineRegular
import Ricci5.EguchiHansonEulerAffineMetric

/-! # Planar and vertical components of a rotating affine chart -/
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

theorem phase_plus (a b : ℝ) : phase (a+b) = phase a*phase b := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl

theorem phase_neg (a : ℝ) : conj (phase a) = phase (-a) := by
  simp [phase,←Complex.exp_conj]

theorem planar (a d e : ℝ) :
    (Real.cos a*d-Real.sin a*e:ℝ) - Complex.I*(Real.sin a*d+Real.cos a*e:ℝ) =
      phase (-a) * ((d:ℂ) - Complex.I * e) := by
  rw [phase,Complex.exp_mul_I]
  simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_neg,Real.sin_neg]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

theorem beta_planar (h : x ∈ chart 0) (b : ℝ) (u : Spin) :
    (beta b u x 1 : ℂ) - Complex.I*(Real.sin (x 1)*beta b u x 2:ℝ) =
      phase (-x 3)*turn b (x 0)*slant u := by
  have y := Real.sin_pos_of_mem_Ioo h.2
  simp only [beta,cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons,mul_div_cancel₀ _ y.ne']
  rw [planar]
  simp [rates,slant]
  ring

theorem beta_axis (x : Space4) (b : ℝ) (u : Spin) :
    beta b u x 3 + Real.cos (x 1) * beta b u x 2 = u 2 := by
  simp [beta,rates]

theorem vertical_fibreVector (p : C2) (c e : ℂ) :
    vertical p (fibreVector c e p) = CapMetric.weight p.1 * e * p.2 := by
  simp only [vertical,fibreVector,CapMetric.coefficient,←Complex.mul_conj]
  change _ + 2*p.2*conj p.1*_ = _
  ring

variable [FlatShape]

theorem vertical_ext {p v w : C2} (h : v.1 = w.1) (g : vertical p v = vertical p w) :
    v = w := by
  have hp : (CapMetric.weight p.1:ℂ) ≠ 0 := by exact_mod_cast (weight_pos p.1).ne'
  apply Prod.ext h
  rw [vertical,vertical,h] at g
  exact mul_left_cancel₀ hp (add_right_cancel g)

theorem first_euler (h : x ∈ chart a) (v : Space4) :
    (eulerTangent a x v).1 = CapMetric.weight (eulerPoint a x).1 *
      phase (-x 2) * ((v 1:ℂ)-Complex.I*(Real.sin (x 1)*v 2:ℝ))/2 := by
  have k : (Real.cos (x 1/2):ℂ) ≠ 0 := by exact_mod_cast (half_cos_pos h).ne'
  rw [euler_weight h,show Real.sin (x 1)=2*Real.sin (x 1/2)*Real.cos (x 1/2) by
    simpa only [show 2*(x 1/2)=x 1 by ring] using Real.sin_two_mul (x 1/2)]
  dsimp only [eulerTangent]
  push_cast
  field_simp

end Ricci5.ALE
