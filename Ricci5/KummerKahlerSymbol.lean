import Ricci5.KummerWirtinger

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The two columns of a determinant-one divergence-free inverse Hermitian
metric commute as (1,0) vector fields. The alternating form on the two
holomorphic coordinates exchanges the two halves of the Hodge system. -/
noncomputable section
namespace Ricci5.Kummer.Wirtinger

abbrev Vec := Fin 2 → Scalar
abbrev Mat := Fin 2 → Fin 2 → Scalar

def det (h : Mat) := h 0 0*h 1 1-h 0 1*h 1 0

structure KahlerVolume (h : Mat) : Prop where
  herm : ∀ i j, cj (h i j)=h j i
  det_one : det h=1
  div : ∀ j, Z 0 (h 0 j)+Z 1 (h 1 j)=0

def column (h : Mat) (b : Fin 2) (f : Scalar) := ∑ a, h a b*Z a f

theorem columns_commute {h : Mat} (m : KahlerVolume h) (i b j : Fin 2) :
    column h b (h i j)=column h j (h i b) := by
  have hd (k : Fin 2) := congrArg (Z k) m.det_one
  simp only [det,Z,W_sub,W_mul,W_one] at hd
  have h0 := m.div 0
  have h1 := m.div 1
  have he (k : Fin 2) : column h 0 (h k 1)=column h 1 (h k 0) := by
    fin_cases k
    · change column h 0 (h 0 1)=column h 1 (h 0 0)
      simp only [column,Fin.sum_univ_two]
      apply ext; intro p
      have d := congrArg (atPoint p) (hd 1)
      have x := congrArg (atPoint p) h0
      have y := congrArg (atPoint p) h1
      simp only [atPoint_apply,sub_apply,add_apply,mul_apply,zero_apply] at d x y ⊢
      linear_combination -d+(h 0 0).val p*y-(h 0 1).val p*x
    · change column h 0 (h 1 1)=column h 1 (h 1 0)
      simp only [column,Fin.sum_univ_two]
      apply ext; intro p
      have d := congrArg (atPoint p) (hd 0)
      have x := congrArg (atPoint p) h0
      have y := congrArg (atPoint p) h1
      simp only [atPoint_apply,sub_apply,add_apply,mul_apply,zero_apply] at d x y ⊢
      linear_combination d+(h 1 0).val p*y-(h 1 1).val p*x
  fin_cases b <;> fin_cases j <;> first | rfl | exact he i | exact (he i).symm

theorem bar_div {h : Mat} (m : KahlerVolume h) (i : Fin 2) :
    B 0 (h i 0)+B 1 (h i 1)=0 := by
  calc
    _ = B 0 (cj (h 0 i))+B 1 (cj (h 1 i)) := by rw [m.herm,m.herm]
    _ = cj (Z 0 (h 0 i)+Z 1 (h 1 i)) := by simp only [B,Z,W_cj,Bool.not_true,cj_add]
    _ = 0 := by rw [m.div,cj_zero]

def raise (h : Mat) (w : Vec) (j : Fin 2) := ∑ i, h i j*w i
def pair (h : Mat) (w z : Vec) := ∑ j, raise h w j*cj (z j)
def omega (w z : Vec) := w 0*z 1-w 1*z 0

def partner (h : Mat) (w : Vec) : Vec := ![-cj (raise h w 1),cj (raise h w 0)]

theorem omega_partner {h : Mat} (m : KahlerVolume h) (w z : Vec) :
    omega w (partner h z)=pair h w z := by
  simp [omega,pair,partner,raise,Fin.sum_univ_two,cj_add,cj_mul,m.herm]
  ring

theorem partner_twice {h : Mat} (m : KahlerVolume h) (w : Vec) : partner h (partner h w)= -w := by
  have hd := m.det_one
  unfold det at hd
  funext i
  fin_cases i
  · change partner h (partner h w) 0= -(w 0)
    simp [partner,raise,Fin.sum_univ_two,cj_add,cj_mul,cj_neg,m.herm]
    apply ext; intro p
    have d := congrArg (atPoint p) hd
    simp only [atPoint_apply,sub_apply,add_apply,mul_apply,neg_apply,one_apply] at d ⊢
    linear_combination -(w 0).val p*d
  · change partner h (partner h w) 1= -(w 1)
    simp [partner,raise,Fin.sum_univ_two,cj_add,cj_mul,cj_neg,m.herm]
    apply ext; intro p
    have d := congrArg (atPoint p) hd
    simp only [atPoint_apply,sub_apply,add_apply,mul_apply,neg_apply,one_apply] at d ⊢
    linear_combination -(w 1).val p*d

def curl (w : Vec) : Scalar := Z 0 (w 1)-Z 1 (w 0)
def gauge (h : Mat) (w : Vec) : Scalar := ∑ b, ∑ i, h i b*B b (w i)

theorem gauge_divergence {h : Mat} (m : KahlerVolume h) (w : Vec) :
    B 0 (raise h w 0)+B 1 (raise h w 1)=gauge h w := by
  simp only [raise,gauge,Fin.sum_univ_two,B,W_add,W_mul]
  apply ext; intro p
  have x := congrArg (atPoint p) (bar_div m 0)
  have y := congrArg (atPoint p) (bar_div m 1)
  simp only [atPoint_apply,add_apply,mul_apply,zero_apply] at x y ⊢
  linear_combination (w 0).val p*x+(w 1).val p*y

theorem curl_partner {h : Mat} (m : KahlerVolume h) (w : Vec) :
    curl (partner h w)=cj (gauge h w) := by
  rw [←gauge_divergence m]
  simp [curl,partner,W_neg,W_cj,cj_add]

theorem gauge_partner {h : Mat} (m : KahlerVolume h) {w : Vec} (hC : curl w=0) :
    gauge h (partner h w)=0 := by
  have hz : curl (-w)=0 := by
    change Z 0 (-(w 1))-Z 1 (-(w 0))=0
    simp only [Z,W_neg]
    rw [show W false (axis 0) (w 1)=W false (axis 1) (w 0) from sub_eq_zero.mp hC,sub_self]
  have he := congrArg cj (curl_partner m (partner h w))
  simpa [partner_twice m,hz,cj_zero] using he.symm

end Ricci5.Kummer.Wirtinger
