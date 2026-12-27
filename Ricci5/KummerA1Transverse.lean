import Ricci5.KummerA1Profile

/-! # Projection for a profile independent of the arclength variable -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

variable {F G : Scalar} {a p q d r h c : ℝ} {z y x : Y} {i : Dir} {n : ℕ}

def normalMap : Position := fun z => normalPart z.2

theorem normal_subst (p : Fraction a) (n : ℕ) : Subst unitCyl unitCyl a n normalMap := by
  constructor
  · intro z e
    exact cyl_in e.1 ((normal_norm _).trans_lt (cyl_norm e))
  intro i
  by_cases v : i=0
  · have j : part normalMap i = fun _ => 0 := by funext z; simp [part,normalMap,normal_apply,v]
    rw [j]
    exact Reg.const _ _ _ _
  have j : part normalMap i = sp i := by funext z; simp [sp,part,normalMap,normal_apply,v]
  rw [j]
  exact sp_reg _ _ _ p _ _

def skewFactor (a : ℝ) := kernel (2+a) ∘ lift normalMap
def slopeFactor (a : ℝ) := kernel (1+a) * sp 0
def skewField (a : ℝ) := skewFactor a * sp (1:N).succ
def slopeField (a : ℝ) := slopeFactor a * sp (0:N).succ

theorem skew_reg (p : Fraction a) : Reg unitCyl a 3 (skewField a) := by
  have t : Reg unitCyl a 3 (kernel (2+a) * sp (1:N).succ) := by
    apply Hom.reg p
    convert (kernel_hom (2+a)).coord (1:N).succ using 1
    push_cast
    ring
  have e : skewField a = (kernel (2+a) * sp (1:N).succ) ∘ lift normalMap := by
    funext z
    simp [skewField,skewFactor,sp,lift,normalMap,normal_apply]
  rw [e]
  exact t.compThree p (normal_subst p _)

theorem slope_reg (p : Fraction a) : Reg unitCyl a 3 (slopeField a) := by
  apply Hom.reg p
  unfold slopeField slopeFactor
  convert ((kernel_hom (1+a)).coord 0).coord (0:N).succ using 1
  push_cast
  ring

theorem skew_even (z : Y) : skewFactor a (mirror z) = skewFactor a z := by
  simp [skewFactor,kernel,mirror_eq,width,lift,normalMap,ball,norm_smul]

theorem slope_even (z : Y) : slopeFactor a (mirror z) = slopeFactor a z := by
  simp [slopeFactor,sp,kernel,mirror_eq,width,ball,norm_smul]

end Sharp

end Ricci5.Kummer.AxisChart
