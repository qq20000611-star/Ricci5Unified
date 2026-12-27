import Ricci5.KummerALEAffineMatch
import Ricci5.EguchiHansonEulerAngular

/-! # Realization of all three horizontal test tensors across the bolt -/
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

open EguchiHanson.AngularForms.FrameJet

def fibreMode (d : Bool) (b : ℝ) (u : Spin) (p j : C2) :=
  let z := orientedAngular d p j
  variationRate b p * (u 0*z.im + u 1*z.re) + u 2*variation b p j

theorem decompose (a : ℝ) (u : Spin) (x : Space4) :
    tensorMode a u x = u 0 • tensorMode a (testAxis 0) x +
      u 1 • tensorMode a (testAxis 1) x + u 2 • tensorMode a areaDirection x := by
  simp only [tensorMode,←tensor_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensor,testAxis,areaDirection,Fin.ext_iff] <;> ring

theorem apply_tensor (A D : Mat4) (j : Space4) :
    j ⬝ᵥ (inBasis A D *ᵥ j) = (A *ᵥ j) ⬝ᵥ (D *ᵥ (A *ᵥ j)) := by
  rw [inBasis,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

variable [FlatShape]

theorem fibreMode_change (hb : 0 < b) (h : p.1 ≠ 0) (d : Bool) (u : Spin) (j : C2) :
    fibreMode (!d) b u (affineChange p) (fderiv ℂ affineChange p j) = fibreMode d b u p j := by
  simp only [fibreMode,orientedAngular_change d h,chart_change hb h,variationRate,
    EHMaximum.fibreSquare_change h]

theorem fibreMode_euler (ha : 0 < a) (h : x ∈ chart a) (u : Spin) (j : Space4) :
    let V := adaptedForm a x *ᵥ j
    fibreMode false (a^2) u (eulerPoint a x) (eulerTangent a x j) =
      V ⬝ᵥ (tensorMode a u x *ᵥ V) := by
  have r : (x 0)^4 = a^4 + fibreSquare (eulerPoint a x) := by
    have e := momentum_sq (t:=a^2) (eulerPoint a x)
    rw [euler_momentum ha h] at e
    linarith
  obtain ⟨f,g⟩ := angular_kernel_modes ha h j
  dsimp only
  rw [decompose]
  simp only [testAxis,fibreMode,orientedAngular,Bool.false_eq_true,ite_false,Complex.neg_im,
    Complex.neg_re,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
    radial_match _ r,area_variation_is_kernel_mode ha h,f,g]
  ring

theorem pull_TT (ha : 0 < a) (h : x ∈ chart a) (u : Spin) (j : Space4) :
    let V := eulerJac a x *ᵥ j
    V ⬝ᵥ (TT (a^2) u (fromEuler a x) *ᵥ V) =
      fibreMode false (a^2) u (eulerPoint a x) (eulerTangent a x j) := by
  dsimp only
  rw [TT,apply_tensor,mulVec_mulVec,coframe_change ha h,mode_eq]
  change _ ⬝ᵥ (tensorMode a u (toEuler (a^2) (fromEuler a x)) *ᵥ _) = _
  rw [to_from ha h]
  exact (fibreMode_euler ha h u j).symm

end Ricci5.ALE
