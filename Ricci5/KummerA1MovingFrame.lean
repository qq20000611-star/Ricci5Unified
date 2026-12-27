import Ricci5.KummerA1ShearTransport

/-! # Differentiation of the frame connection along the axis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

open scoped Matrix
variable {F H Z : Scalar} {G : MF Ix} {A M P Q : MF N} {D : Set Y} {a d r c ε S T L : ℝ}
  {i j l : N} {b : Ix} {z y : Y} {W : VF Ix} {φ : Position}

def frameForm (A : MF N) (i : Dir) := mm (trp A) (MD i A)

theorem frame_form_smooth (h : SM D A) (i : Dir) : SM D (frameForm A i) :=
  h.tr.mm_reg (h.partial _)

theorem frame_derivative [OpenD D] (h : SM D A) (g : SM D M) (v : Parallel D M A)
    (e : z ∈ D) (u : (mat M z)ᵀ = -(mat M z)) (d : Dir) :
    mat (MX 0 (frameForm A d)) z = (mat A z)ᵀ * mat (MD d M) z * mat A z := by
  have s : mat (MD (some 0) A) z = mat M z * mat A z := v e
  have r : mat (MD (some 0) (MD d A)) z = mat (MD d (MX 0 A)) z :=
    Matrix.ext fun i j => (h i j).swap _ _ e
  rw [frameForm,MX,h.tr.deriv (h.partial d) _ e,mat_Dtr,mat_tr,r,md_congr v _ e,
    g.deriv h _ e,s,Matrix.transpose_mul,u]
  simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_add,Matrix.mul_assoc]
  abel

def fixedWheel : MF N := matrixField fun _ => wheel

theorem fixed_smooth (D : Set Y) : SM D fixedWheel := fun _ _ => Smooth.const _ _
theorem fixed_compatible [OpenD D] (a ε : ℝ) : Compatible D fixedWheel (angular a ε) := by
  intro z e
  have b : EqOn (mat fixedWheel) (fun _ => wheel) D := fun _ _ => rfl
  rw [angular_skew,MX,md_const b _ e,b e,angular_mat]
  simp

theorem wheel_parallel [OpenD D] (h : SM D A) (v : Parallel D (angular a ε) A)
    (e : z ∈ D) :
    mat (MX 0 (mm (mm (trp A) fixedWheel) A)) z = 0 :=
  (fixed_compatible a ε).deriv v (fixed_smooth _) h e

end Sharp

end Ricci5.Kummer.AxisChart
