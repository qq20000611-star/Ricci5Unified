import Ricci5.KummerDualCommutator

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The mixed covariant trace agrees with the differentiated Hodge
equations after raising the free index. -/
noncomputable section
namespace Ricci5.Kummer.Wirtinger
open CanonicalForm


local instance : IsRightCancelAdd Scalar where
  add_right_cancel _ _ _ h := ext fun p => by
    have e := congrArg (atPoint p) h
    simp only [atPoint_apply,add_apply] at e
    exact add_right_cancel e

variable {h : Mat}

theorem column_flux (m : KahlerVolume h) (w : Vec) (j : Fin 2) :
    (∑ a, ∑ b, h a b*Z a (raise h (barJet w b) j))=rowFlux h w j := by
  have col (i b : Fin 2) := columns_commute m i b j
  simp only [column,Fin.sum_univ_two] at col
  have swap (a b i : Fin 2) : B b (Z a (w i))=Z a (B b (w i)) := W_comm ..
  simp only [rowFlux,raise,barJet,gauge,curl,Fin.sum_univ_two,W_add,W_mul,W_sub,swap]
  linear_combination (B 0 (w 0))*col 0 0+(B 1 (w 0))*col 0 1+
    (B 0 (w 1))*col 1 0+(B 1 (w 1))*col 1 1

theorem raise_rough (m : KahlerVolume h) (w : Vec) (j : Fin 2) :
    raise h (roughCovector h w) j=C 8*rowFlux h w j := by
  rw [←column_flux m w j]
  simp_rw [←raise_covZ m]
  simp only [raise,rough_half m,Fin.sum_univ_two]
  ring

end Ricci5.Kummer.Wirtinger
