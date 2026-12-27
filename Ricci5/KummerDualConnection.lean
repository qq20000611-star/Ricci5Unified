import Ricci5.KummerKahlerSymbol

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Connection on (1,0)-covectors. With the inverse Hermitian metric h
the coefficient in the covector derivative has the opposite sign to
that for vectors. Here it is determined by metric compatibility. -/
noncomputable section
namespace Ricci5.Kummer.Wirtinger
open CanonicalForm


local instance : IsRightCancelAdd Scalar where
  add_right_cancel _ _ _ h := ext fun p => by
    have e := congrArg (atPoint p) h
    simp only [atPoint_apply,add_apply] at e
    exact add_right_cancel e

variable {h : Mat}

def lower (h : Mat) (v : Vec) : Vec :=
  ![h 1 1*v 0-h 1 0*v 1,h 0 0*v 1-h 0 1*v 0]

theorem raise_lower (m : KahlerVolume h) (v : Vec) : raise h (lower h v)=v := by
  have d := m.det_one
  unfold det at d
  funext j
  fin_cases j
  · change raise h (lower h v) 0=v 0
    simp only [raise,lower,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    linear_combination (v 0)*d
  · change raise h (lower h v) 1=v 1
    simp only [raise,lower,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    linear_combination (v 1)*d

theorem lower_raise (m : KahlerVolume h) (v : Vec) : lower h (raise h v)=v := by
  have d := m.det_one
  unfold det at d
  funext j
  fin_cases j
  · change lower h (raise h v) 0=v 0
    simp only [raise,lower,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    linear_combination (v 0)*d
  · change lower h (raise h v) 1=v 1
    simp only [raise,lower,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    linear_combination (v 1)*d

def dualCoeff (h : Mat) (a i k : Fin 2) := lower h (fun j => Z a (h k j)) i

theorem dual_metric (m : KahlerVolume h) (a k j : Fin 2) :
    ∑ i, h i j*dualCoeff h a i k=Z a (h k j) :=
  congrFun (raise_lower m (fun l => Z a (h k l))) j

theorem dual_symmetric (m : KahlerVolume h) (a i k : Fin 2) :
    dualCoeff h a i k=dualCoeff h i a k := by
  have u : dualCoeff h 0 1 k=dualCoeff h 1 0 k := by
    have e := columns_commute m k 0 1
    simp only [column,Fin.sum_univ_two] at e
    simp only [dualCoeff,lower,Matrix.cons_val_zero,Matrix.cons_val_one]
    linear_combination e
  fin_cases a <;> fin_cases i <;> first | rfl | exact u | exact u.symm

def covZ (h : Mat) (a : Fin 2) (v : Vec) : Vec :=
  fun i => Z a (v i)+∑ k, dualCoeff h a i k*v k

theorem raise_covZ (m : KahlerVolume h) (a : Fin 2) (v : Vec) (j : Fin 2) :
    raise h (covZ h a v) j=Z a (raise h v j) := by
  have t (k) := dual_metric m a k j
  simp only [Fin.sum_univ_two] at t
  simp only [raise,covZ,Fin.sum_univ_two,Z,W_add,W_mul]
  linear_combination (v 0)*t 0+(v 1)*t 1

theorem dual_compatible (m : KahlerVolume h) (a : Fin 2) (v w : Vec) :
    Z a (pair h v w)=pair h (covZ h a v) w+pair h v (fun i => B a (w i)) := by
  simp only [pair,Fin.sum_univ_two,raise_covZ m,Z,B,W_add,W_mul,W_cj,Bool.not_false]
  ring

end Ricci5.Kummer.Wirtinger
