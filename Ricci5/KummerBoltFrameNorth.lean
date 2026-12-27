import Ricci5.KummerBoltFrameCoordinates
import Ricci5.EguchiHansonEulerAffineTensor

/-! # Complex horizontal and vertical components in the Euler coframe -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

theorem phase_cancel (t : ℝ) : phase (-t) * phase t = 1 := by
  rw [← ALE.phase_plus,neg_add_cancel]
  simp [phase]

theorem first_eq [FlatShape] (k : x 0 ≠ 0) (a : ℝ) (v : Space4) :
    horizontal false (x 0) (ALE.fromEuler a x) (Spatial.θ a x v) =
      CapMetric.weight (eulerPoint a x).1 * phase (-x 2) *
        ((v 1:ℂ) - Complex.I * (Real.sin (x 1)*v 2:ℝ)) / 2 := by
  change horizontal _ _ _ (adaptedForm a x *ᵥ v) = _
  rw [horizontal,point_north,coframe_values]
  have u : (x 0:ℂ) ≠ 0 := by exact_mod_cast k
  simp only [angle,ALE.fromEuler,Bool.false_eq_true,ite_false,one_mul,cons_val_zero,
    cons_val_one,cons_val_two,cons_val_three,head_cons,tail_cons,neg_add,ALE.phase_plus]
  have e := phase_cancel (x 3)
  rw [show phase (x 3) = (Real.cos (x 3):ℂ) + Real.sin (x 3)*Complex.I by
    rw [phase,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]] at e
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_neg,Complex.ofReal_add]
  field_simp
  linear_combination (norm := (ring_nf; rw [Complex.I_sq]; ring)) ((CapMetric.weight (eulerPoint a x).1:ℂ) *
    phase (-x 2)* ((v 1:ℂ)-Complex.I*Real.sin (x 1)*v 2)) * e

end Ricci5.BoltFrame
