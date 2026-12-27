import Ricci5.KummerB3RicciChange

/-! # Cancellation of mixed axial derivatives in the linear term -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor


def horizontal (v : Field) : Second I := fun i j => vertical (v.dd i j.succ)

variable (v : Field) (m : Slice)

theorem gamma_horizontal (a i j k : I) :
    gamma m.dual (v.ordered a.succ) i.succ j.succ k.succ =
      gamma m.b (horizontal v a) i j k := by
  simp [gamma,Slice.dual,split_sum,koszul,horizontal,vertical,Field.ordered]

theorem deturck_horizontal (a j : I) :
    deturck m.dual (v.ordered a.succ) j.succ =
      deturck m.b (horizontal v a) j +
        m.c*(2*v.dd a 0 j.succ 0-v.dd a j.succ 0 0)/2 := by
  have he : v.dd a 0 0 j.succ = v.dd a 0 j.succ 0 :=
    congrFun (congrFun (v.ddsym a 0) j.succ) 0
  simp [deturck,Slice.dual,split_sum,koszul,horizontal,vertical,Field.ordered,he]
  ring

theorem linear_horizontal (i j : I) :
    twiceLinear m.dual v.ordered i.succ j.succ =
      twiceLinear m.b (horizontal v) i j +
        m.c*(v.dd i 0 j.succ 0 + v.dd j 0 i.succ 0 - v.zz i.succ j.succ - v.dd j i.succ 0 0) := by
  rw [twiceLinear,split_sum]
  simp only [gamma_horizontal,twiceLinear]
  simp [gamma,Slice.dual,split_sum,koszul,Field.ordered]
  ring

/-- There is no axial price for a second derivative of the lapse or
of the off-diagonal perturbation. Their linear terms cancel exactly. -/
theorem principal_horizontal (i j : I) :
    principal m.dual v.ordered i.succ j.succ =
      principal m.b (horizontal v) i j - m.c*v.zz i.succ j.succ := by
  rw [principal,linear_horizontal,deturck_horizontal,deturck_horizontal,principal,v.scalar j i]
  ring

def nonlinear (d : Five) (i j : I) :=
  quadraticRicci d (v.first m) i.succ j.succ +
  principal (d-m.dual) v.ordered i.succ j.succ +
  principal d (v.adjustment m) i.succ j.succ

theorem expansion (d : Five) (i j : I) :
    modified d (v.first m) (v.covariant m) i.succ j.succ =
      principal m.b (horizontal v) i j - m.c*v.zz i.succ j.succ +
      nonlinear v m d i j := by
  unfold Field.covariant
  rw [decomposition d m.dual,principal_horizontal]
  rfl

end Ricci5.Kummer.Projection.Tensor
