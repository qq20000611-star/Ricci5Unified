import Ricci5.KummerA1ShearGeometry

/-! # Normal first derivatives of the two test fields at all points of the axis -/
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

theorem odd_field (h : ∀ z, F (mirror z) = F z) (i : N) :
    HasParity unitCyl (-1) (F * sp i.succ) := by
  intro z _
  rw [Pi.mul_apply,h,Pi.mul_apply,mirror_eq,sp,sp,reflect_apply,sign_succ]
  ring

def cross (ε : ℝ) (F : Scalar) (i : N) := scaledField ε (F * sp i.succ)

theorem cross_zero (ε : ℝ) (F : Scalar) (i : N) (t b : ℝ) : cross ε F i (pin t b) = 0 := by
  have h : sp i.succ (pin t b) = 0 := by simp [pin,sp,axisPt,e]
  simp [cross,scaledField,h]

theorem cross_dx (ε : ℝ) (f : Smooth past F) (i j : N) (t b : ℝ) (v : t < 0) :
    X j.succ (cross ε F i) (pin t b) =
      if j=i then ε * F (pin t b) else 0 := by
  have m : pin t b ∈ past := v
  have l : sp i.succ (pin t b) = 0 := by simp [pin,sp,axisPt,e]
  have s := smooth_sp past i.succ
  unfold X cross scaledField
  rw [(f.mul s).pscale _ _ m,f.pmul s _ m]
  simp [l,unit]

theorem skew_smooth (a : ℝ) : Smooth past (skewFactor a) := by
  have c : ContDiff ℝ ∞ (lift normalMap) := by
    have n : ContDiff ℝ ∞ normalMap := contDiff_snd.sub (axis_smooth.snd)
    exact contDiff_fst.prodMk n
  exact fun z e => ((kernel_hom (2+a)).smooth _ (show lift normalMap z ∈ past from e)).comp z
    c.contDiffAt

theorem slope_smooth (a : ℝ) : Smooth past (slopeFactor a) :=
  ((kernel_hom (1+a)).coord 0).smooth

theorem skew_axis (a t b : ℝ) : skewFactor a (pin t b) = Real.sqrt (-t) ^ (2+a) := by
  simp [skewFactor,kernel,lift,normalMap,width,pin,ball_zero]

end Sharp

end Ricci5.Kummer.AxisChart
