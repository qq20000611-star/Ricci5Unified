import Ricci5.KummerALEComponents

/-! # Matching the actual affine Lie field with the material derivative in the Euler frame -/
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

variable [FlatShape]

theorem euler_scale (h : x ∈ chart a) (b : ℝ) :
    scaleSq b (eulerPoint a x) = rad b (discRoot a (x 0))^2 := by
  rw [scaleSq,euler_fibreSquare h,rad_sq]

theorem weighted_fibre (h : x ∈ chart a) :
    (CapMetric.weight (eulerPoint a x).1:ℂ)*(eulerPoint a x).2 =
      discRoot a (x 0)*phase (x 3+x 2) := by
  have y : (Real.cos (x 1/2):ℂ) ≠ 0 := by exact_mod_cast (half_cos_pos h).ne'
  rw [euler_weight h]
  dsimp only [eulerPoint]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one]
  field_simp

theorem weighted_conjugate (h : x ∈ chart a) :
    (CapMetric.weight (eulerPoint a x).1:ℂ)*conj (eulerPoint a x).2 =
      discRoot a (x 0)*phase (-x 3)*phase (-x 2) := by
  have g := congrArg (⇑(starRingEnd ℂ)) (weighted_fibre h)
  simpa only [map_mul,Complex.conj_ofReal,phase_neg,neg_add,phase_plus,mul_assoc] using g

theorem tangent_field (ha : 0 < a) (h : x ∈ chart a) (b : ℝ) (u : Spin) :
    eulerTangent a x (beta b u (fromEuler a x)) = affineField false b u (eulerPoint a x) := by
  have z := beta_planar (from_mem ha h) b u
  have k := beta_axis (fromEuler a x) b u
  apply vertical_ext (p:=eulerPoint a x)
  · rw [first_euler h]
    change (CapMetric.weight (eulerPoint a x).1:ℂ) * phase (-x 2) *
      ((beta b u (fromEuler a x) 1:ℂ) - Complex.I*
        (Real.sin (fromEuler a x 1)*beta b u (fromEuler a x) 2:ℝ))/2 = _
    rw [z,affineField,euler_scale h]
    dsimp only [fibreVector,signedSlant,fromEuler,turn]
    simp only [cons_val_zero,cons_val_three,head_cons,tail_cons,Bool.false_eq_true,ite_false]
    push_cast
    rw [show ∀ t l z : ℂ, t*l^2*z/2 = t*l*(l*z)/2 from fun t l z => by ring,
      weighted_conjugate h]
    ring
  rw [vertical_euler ha h,affineField,vertical_fibreVector,
    mul_right_comm _ (twist u),weighted_fibre h,beta_zero]
  change beta b u (fromEuler a x) 3 + Real.cos (x 1)*beta b u (fromEuler a x) 2 = _ at k
  rw [k,twist]
  push_cast
  ring

theorem derivative_match (ha : 0 < a) (h : x ∈ chart a) (b : ℝ) (u : Spin) :
    HasDerivAt (fun t : ℝ => eulerPoint a (x + t • beta b u (fromEuler a x)))
      (affineField false b u (eulerPoint a x)) 0 :=
  (eulerPoint_line ha h _).congr_deriv (tangent_field ha h b u)

end Ricci5.ALE
