import Ricci5.KummerA1Shear

/-! # The connection of a mixed shear at a zero of the coefficient -/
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

theorem shear_identity (v : F z = 0) : mat (shear F) z = 1 := by
  ext b c
  rw [mat_apply,Matrix.one_apply,shear]
  split
  · next u => simp [v,off_ne u]
  rfl

theorem shear_gamma (v : F z = 0) (b c d : Ix) :
    gamma (shear F) b c d z = firstKind (shear F) c b d z := by
  have m : mat (conn (shear F) c) z = mat (firstKind (shear F) c) z := by
    rw [conn,mat_mm,mat_mi,shear_identity v,Matrix.inv_eq_left_inv (one_mul _),Matrix.one_mul]
  exact congrArg (fun g => g b d) m

@[simp] theorem shear_nn (F : Scalar) (i j : N) :
    shear F i.succ j.succ = fun _ => if i=j then 1 else 0 := by
  simp [shear,off]

@[simp] theorem shear_nt (F : Scalar) (i : N) :
    shear F i.succ 0 = if i=0 then F else fun _ => 0 := by
  simp only [shear,off,Fin.succ_ne_zero,Fin.succ_inj]
  simp

@[simp] theorem shear_tn (F : Scalar) (i : N) :
    shear F 0 i.succ = if i=0 then F else fun _ => 0 := by
  rw [show shear F 0 i.succ = shear F i.succ 0 from
    funext fun z => shear_sym F univ z (mem_univ _) _ _,shear_nt]

theorem shear_connection (v : F z=0) (i j : N) :
    gamma (shear F) i.succ 0 j.succ z = (1/2) *
      ((if i=0 then X j.succ F z else 0) - (if j=0 then X i.succ F z else 0)) := by
  rw [shear_gamma v,firstKind,shear_nn,shear_tn,shear_nt]
  split_ifs <;> simp [X]

theorem shear_second (v : F z=0) :
    gamma (shear F) 0 (0:N).succ (0:N).succ z = X (0:N).succ F z := by
  rw [shear_gamma v,firstKind,shear_nn,shear_tn]
  simp only [X,pd_constant,↓reduceIte]
  ring

end Sharp

end Ricci5.Kummer.AxisChart
