import Ricci5.KummerA1FirstData

/-! # Cancellation of the arclength origin velocity in the differentiated gauge -/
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

def rotated (A : MF N) := mm (mm (trp A) fixedWheel) A
def velocityForm (Z : Scalar) (A : MF N) : MF N :=
  fun i j => frameForm A none i j - frameForm A (some 0) i j * Dt Z

theorem FirstData.form (h : FirstData D (shear F) Z A) (i j : N) :
    EqOn (W₁ Z A i j) (velocityForm Z A i j) D := by
  intro z e
  have b (k : N) : mi A i k z = A k i z := congrArg (fun B => B i k) (h.inv e)
  simp only [W₁,mm,normalDrift,h.origin_velocity e,b,mul_sub,Finset.sum_sub_distrib,
    velocityForm,Pi.sub_apply,Pi.mul_apply,frameForm,trp,MD,Dt,X,Finset.sum_mul, mul_assoc]

theorem FirstData.form_smooth [OpenD D] (h : FirstData D (shear F) Z A) :
    SM D (W₁ Z A) :=
  fun i j => ((frame_form_smooth h.frame none i j).sub
    ((frame_form_smooth h.frame (some 0) i j).mul (h.axis.partial none))).congr (h.form i j).symm

theorem FirstData.form_dx [OpenD D] (h : FirstData D (skewMetric a ε) Z A)
    (l : D ⊆ past) (e : z ∈ D) (d : Dir) (i j : N) :
    X 0 (frameForm A d i j) z = pd d (spin a ε) z * rotated A i j z := by
  have g : SM D (angular a ε) := fun i j => (angular_smooth _ _ i j).restrict l
  have u := frame_derivative h.frame g (h.skew l) e (angular_skew _ _ _) d
  rw [angular_deriv _ _ _ (l e),Matrix.mul_smul,Matrix.smul_mul] at u
  exact congrArg (fun B => B i j) u

theorem FirstData.gauge_dx [OpenD D] (h : FirstData D (skewMetric a ε) Z A)
    (l : D ⊆ past) (e : z ∈ D) (i j : N) :
    X 0 (W₁ Z A i j) z = Dt (spin a ε) z * rotated A i j z := by
  have g := frame_form_smooth h.frame (some 0) i j
  have u := h.axis.partial none
  have v := (frame_form_smooth h.frame none i j).psub (g.mul u) (some 0) e
  rw [Pi.sub_apply,g.pmul u _ e,Pi.add_apply,Pi.mul_apply,Pi.mul_apply] at v
  refine (pd_congr (h.form i j) _ e).trans (v.trans ?_)
  have t := h.form_dx l e (some 0) i j
  change _ = X 0 _ z * _ at t
  rw [spin_space _ _ (l e),zero_mul] at t
  have s := h.steady e
  unfold X Dt at s
  unfold X at t
  rw [t,s,zero_mul,mul_zero,zero_add,sub_zero]
  exact h.form_dx l e none i j

end Sharp

end Ricci5.Kummer.AxisChart
