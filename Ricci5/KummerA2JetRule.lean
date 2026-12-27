import Ricci5.KummerA2Symmetric
import Ricci5.KummerA2RegularSolution

/-! # Rules for the Laplacian, endpoint values and regular solution jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {m : Motion} {s : ℝ} {F L : Field} {G : Ix → Field} {U V : Tower} {B : ℝ}

theorem Transforms.add (a : Transforms m s F) (b : Transforms m s L) :
    Transforms m s (F+L) := fun z => by simp only [Pi.add_apply,a z,b z,mul_add]
theorem Transforms.sub (a : Transforms m s F) (b : Transforms m s L) :
    Transforms m s (F-L) := fun z => by simp only [Pi.sub_apply,a z,b z,mul_sub]

theorem JetRule.add (a : JetRule m s U) (b : JetRule m s V) :
    JetRule m s (U+V) := fun w => (a w).add (b w)
theorem JetRule.sub (a : JetRule m s U) (b : JetRule m s V) :
    JetRule m s (U-V) := fun w => (a w).sub (b w)

@[simp] theorem Motion.char_second (m : Motion) (i : Ix) : m.char (second i) = 1 := by
  simp only [second,Motion.char,mul_one,m.sign_sq]
@[simp] theorem Motion.char_dt (m : Motion) : m.char dt = 1 := by
  simp [dt,Motion.char,Motion.sign]

theorem JetRule.trace (a : JetRule m s U) : Transforms m s (trace₅ U) := by
  intro z
  simp only [trace₅,a _ z,Motion.char_second,mul_one,Finset.mul_sum]

theorem JetRule.operator (a : JetRule m s U) : Transforms m s (P U) := by
  have e := a dt
  rw [Motion.char_dt,mul_one] at e
  exact e.sub a.trace

theorem Transforms.velocity (p : Transforms m s F) (f : Data F) (d : 0 < B) :
    Transforms m s (AxisHeat.velocity B F) :=
  p.add (p.potential f d).trace

theorem Transforms.rough (p : Transforms m s F) (f : Data F) (d : 0 < B) :
    JetRule m s (roughJet B F) := by
  intro w
  by_cases e : w = dt
  · rw [e,rough_dt,Motion.char_dt,mul_one]
    exact p.velocity f d
  rw [roughJet,ite_eq_right e]
  exact p.potential f d w

theorem Transforms.regular {T a M : ℝ} (p : Transforms m s F) (f : Refined T a M F G)
    (d : 0 < B) : JetRule m s (regularJet B F G) := by
  intro w
  unfold regularJet
  split
  · rename_i i
    simpa only [Motion.char,Motion.sign,mul_one,one_mul] using!
      (p.derivative (f.along i)).velocity (f.grad i).data d
  · rename_i i
    simpa only [Motion.char,Motion.sign,mul_one,one_mul] using!
      (p.derivative (f.along i)).velocity (f.grad i).data d
  · exact p.rough f.base.data d _

end Ricci5.Kummer.AxisHeat
