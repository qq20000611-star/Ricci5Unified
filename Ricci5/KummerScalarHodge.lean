import Ricci5.KummerKahlerSymbol

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Scalar potentials for the two complex Hodge rows in a Kähler chart.
The determinant of the inverse metric may vary. Its variation is included
inside the divergence in the second scalar equation. -/
noncomputable section
namespace Ricci5.Kummer.Wirtinger

def holGradient (f : Scalar) : Vec := fun i => Z i f

def barDiv (v : Vec) : Scalar := B 0 (v 0)+B 1 (v 1)

def multiplyVec (b : Scalar) (v : Vec) : Vec := fun i => b*v i

theorem gradient_curl (f : Scalar) : curl (holGradient f)=0 := by
  unfold curl holGradient
  exact sub_eq_zero.mpr (W_comm false false _ _ f)

theorem curl_partner_div (H : Mat) (v : Vec) :
    curl (partner H v)=cj (barDiv (raise H v)) := by
  simp [curl,partner,barDiv,W_neg,W_cj,cj_add]

/-- The Kähler cofactor condition is on the inverse times its density. -/
def cofactorClosed (D : Scalar) (H : Mat) : Prop :=
  ∀ i, B 0 (D*H i 0)+B 1 (D*H i 1)=0

theorem cofactor_flux {D : Scalar} {H : Mat} (closed : cofactorClosed D H) (v : Vec) :
    barDiv (multiplyVec D (raise H v))=D*gauge H v := by
  have fl (j : Fin 2) : D*raise H v j=(D*H 0 j)*v 0+(D*H 1 j)*v 1 := by
    simp only [raise,Fin.sum_univ_two]; ring
  simp only [barDiv,multiplyVec,fl,B,W_add,W_mul,gauge,Fin.sum_univ_two]
  apply ext; intro p
  have h₀ := congrArg (atPoint p) (closed 0)
  have h₁ := congrArg (atPoint p) (closed 1)
  simp only [B,W_mul,atPoint_apply,add_apply,mul_apply,zero_apply] at h₀ h₁ ⊢
  linear_combination (v 0).val p * h₀ + (v 1).val p * h₁

theorem partner_flux {D : Scalar} {H : Mat} (herm : ∀ i j, cj (H i j)=H j i) (v : Vec) :
    multiplyVec D (raise H (partner H v))=
      ![-(D*det H)*cj (v 1),(D*det H)*cj (v 0)] := by
  funext i
  have hi : i=0 ∨ i=1 := by omega
  rcases hi with rfl | rfl <;> apply ext <;> intro p <;>
    simp only [multiplyVec,raise,partner,det,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      cj_add,cj_mul,herm,atPoint_apply,add_apply,sub_apply,mul_apply,neg_apply] <;> ring

theorem partner_flux_div {D : Scalar} {H : Mat} {k : ℂ} (herm : ∀ i j, cj (H i j)=H j i)
    (mass : D*det H=C k) (v : Vec) :
    barDiv (multiplyVec D (raise H (partner H v)))= -(C k)*cj (curl v) := by
  rw [partner_flux herm,mass]
  simp only [barDiv,curl,Matrix.cons_val_zero,Matrix.cons_val_one,B,W_mul,W_neg,W_C,W_cj,
    Bool.not_true,cj_sub,neg_zero,zero_mul,zero_add]
  apply ext; intro p
  simp only [atPoint_apply,mul_apply,neg_apply,sub_apply,add_apply]
  ring

/-- Two uncoupled second-order scalar equations compute both first-order
Hodge rows of the reconstructed one-form. No constancy of D is required. -/
theorem scalar_hodge_rows {D : Scalar} {H : Mat} {k : ℂ}
    (herm : ∀ i j, cj (H i j)=H j i) (closed : cofactorClosed D H)
    (mass : D*det H=C k) (f g : Scalar) :
    let v := holGradient f + partner H (holGradient g)
    curl v=cj (barDiv (raise H (holGradient g))) ∧
      D*gauge H v=barDiv (multiplyVec D (raise H (holGradient f))) := by
  dsimp only
  have cadd (u w : Vec) : curl (u+w)=curl u+curl w := by
    simp only [curl,Pi.add_apply,Z,W_add]; ring
  have gadd (u w : Vec) : gauge H (u+w)=gauge H u+gauge H w := by
    simp only [gauge,Fin.sum_univ_two,Pi.add_apply,B,W_add]; ring
  constructor
  · rw [cadd,gradient_curl,zero_add,curl_partner_div]
  · rw [gadd,mul_add,←cofactor_flux closed,←cofactor_flux closed,
      partner_flux_div herm mass,gradient_curl,cj_zero,mul_zero,add_zero]

end Ricci5.Kummer.Wirtinger
