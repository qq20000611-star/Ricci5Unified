import Ricci5.KummerBoltFrameSwitch

/-! # Change of the lifted frame, with signs and phases for the southern patch -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

theorem factor [FlatShape] (h : x ∈ chart a) :
    (point false x).1 ^ 2 / (Complex.normSq (point false x).1:ℂ) = phase (-x 2)^2 := by
  have k : (↑(den true x/den false x):ℂ) ≠ 0 := by
    exact_mod_cast (div_pos (den_pos h _) (den_pos h _)).ne'
  let t := den true x/den false x
  change (↑t*phase (-x 2))^2 / ↑(Complex.normSq (↑t*phase (-x 2))) = _
  change (t:ℂ) ≠ 0 at k
  rw [Complex.normSq_mul,phase_unit,Complex.normSq_ofReal,mul_one]
  push_cast
  field_simp

variable [FlatShape]

theorem switch_vector (h : x ∈ chart a) (r : ℝ) (v : Space4) :
    vector true r x v =
      fderiv ℂ affineChange (point false x) (vector false r x v) := by
  have hp := first_ne h
  have hp' : (↑(Complex.normSq (point false x).1):ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr hp).ne'
  apply ALE.vertical_ext (p:=point true x)
  · rw [change_derivative hp]
    change horizontal true r x v = -((point false x).1^2)⁻¹ * horizontal false r x v
    rw [horizontal,switch h,horizontal]
    simp only [affineChange,weight_inv hp,angle,ite_true,Bool.false_eq_true,ite_false,
      Complex.ofReal_div]
    rw [show -(x 3+x 2) = -x 2 + -x 2 + -(x 3 + -x 2) by ring,
      ALE.phase_plus (-x 2 + -x 2),ALE.phase_plus (-x 2),← sq,← factor h]
    field_simp
  · rw [fibre_vector,switch h,vertical_change hp,fibre_vector,factor h]
    simp only [fibre,angle,ite_true,Bool.false_eq_true,ite_false]
    rw [show x 3 + -x 2 = -x 2 + -x 2 + (x 3+x 2) by ring,
      ALE.phase_plus,ALE.phase_plus (-x 2)]
    ring

end Ricci5.BoltFrame
