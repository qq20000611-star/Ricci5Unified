import Ricci5.KummerBoltFrameNorth
import Ricci5.KummerBoltFrameVector

/-! # Evaluation of both smooth lifted frames on the regular region -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

variable [FlatShape]
variable (ha : 0 < a) (h : x ∈ chart a)
include ha h

theorem tangent (v : Space4) :
    vector false (x 0) (ALE.fromEuler a x) (Spatial.θ a x v) = eulerTangent a x v := by
  have q : (x 0:ℂ) ≠ 0 := by exact_mod_cast (ha.trans h.1).ne'
  have l : (discRoot a (x 0):ℂ) ≠ 0 := by exact_mod_cast (disc_pos ha h.1).ne'
  apply ALE.vertical_ext (p:=point false (ALE.fromEuler a x))
  · rw [ALE.first_euler h]
    exact first_eq (ha.trans h.1).ne' a v
  rw [fibre_vector,point_north,vertical_euler ha h]
  change fibre _ _ _ (adaptedForm a x *ᵥ v) = _
  rw [fibre,coframe_values]
  simp only [angle,ALE.fromEuler,radialLength,angularLength,Bool.false_eq_true,ite_false,
    ite_true,cons_val_zero,cons_val_two,cons_val_three,head_cons,tail_cons]
  push_cast
  field_simp

theorem orth (i : Fin 4) :
    vector false (x 0) (ALE.fromEuler a x) (Spatial.unit i) =
      eulerTangent a x (Spatial.basis a i x) := by
  rw [←Spatial.θ_basis ha h,tangent ha h]

theorem south (i : Fin 4) :
    vector true (x 0) (ALE.fromEuler a x) (Spatial.unit i) =
      fderiv ℂ affineChange (eulerPoint a x) (eulerTangent a x (Spatial.basis a i x)) := by
  rw [switch_vector (ALE.from_mem ha h),orth ha h,point_north]

end Ricci5.BoltFrame
