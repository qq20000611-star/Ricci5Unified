import Ricci5.KummerBochnerIdentity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Pairing the differentiated gauge and curl equations with their
symplectic partner produces the conjugate contribution to the norm. -/
noncomputable section
namespace Ricci5.Kummer.Wirtinger
open CanonicalForm

variable {h : Mat}

theorem row_left (m : KahlerVolume h) (w : Vec) :
    rowFlux h w 0=column h 0 (gauge h w)-B 1 (curl w) := by
  have d : h 0 1*h 1 0-h 1 1*h 0 0= -1 := by
    rw [←m.det_one]; unfold det; ring
  simp only [rowFlux,column,Fin.sum_univ_two,d]
  ring

theorem row_right (m : KahlerVolume h) (w : Vec) :
    rowFlux h w 1=column h 1 (gauge h w)+B 0 (curl w) := by
  have d : h 0 0*h 1 1-h 1 0*h 0 1=1 := by
    rw [mul_comm (h 1 0)]
    exact m.det_one
  simp only [rowFlux,column,Fin.sum_univ_two,d]
  ring

def work (h : Mat) (w : Vec) : Scalar := ∑ j, rowFlux h w j*cj (w j)

theorem partner_work (m : KahlerVolume h) (w : Vec) :
    work h (partner h w)=cj (work h w) := by
  have d := m.det_one
  unfold det at d
  simp only [work,Fin.sum_univ_two,row_left m,row_right m,gauge_partner_eq m,curl_partner m]
  simp only [Fin.sum_univ_two,partner,Matrix.cons_val_zero,Matrix.cons_val_one,cj_neg,cj_cj,column,raise,
    Z,B,W_neg,W_cj,Bool.not_true,Bool.not_false,cj_add,cj_sub,cj_mul,m.herm]
  apply ext
  intro p
  have e := congrArg (atPoint p) d
  simp only [atPoint_apply,sub_apply,add_apply,mul_apply,neg_apply,one_apply] at e ⊢
  linear_combination ((w 1).val p*(cj (W true (axis 0) (curl w))).val p-
    (w 0).val p*(cj (W true (axis 1) (curl w))).val p)*e

theorem bochner_work (m : KahlerVolume h) (w : Vec) :
    trace h (pair h w w)=jetEnergy h w+jetEnergy h (partner h w)+work h w+cj (work h w) := by
  rw [←partner_work m w]
  exact bochner_identity_with_source m w


end Ricci5.Kummer.Wirtinger
