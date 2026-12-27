import Ricci5.KummerMarkedDefiniteness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Linearity, symmetry, and the three-by-three wedge pairing. The same lifted
frame controls all entries. The trace normalizes its common volume factor. -/
noncomputable section
open Function Set
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame

private theorem pure_decomposition {e : ℍ} (h : e.re=0) :
    e=e.imI • component 0 + e.imJ • component 1 + e.imK • component 2 := by
  ext <;> simp [component,imaginary,h]

private theorem reference_linear (P : BackgroundScale) (i : ChartIndex) (q e : ℍ) (he : e.re=0)
    (x v w : C2) :
    let f := fun r => dOne (referenceOne P i (star q*r*q)) x ![v,w]
    f e=e.imI*f (component 0)+e.imJ*f (component 1)+e.imK*f (component 2) := by
  dsimp only
  have h : star q*e*q=e.imI • (star q*component 0*q)+e.imJ • (star q*component 1*q)+
      e.imK • (star q*component 2*q) := by
    conv_lhs => rw [pure_decomposition he]
    simp only [mul_add,add_mul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc]
  simp only [reference_value,h,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
    Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,smul_eq_mul]
  ring

def direction (p : Period) (e : ℍ) : ℝ := (e.imI*p 0+e.imJ*p 1+e.imK*p 2)/magnitude p

theorem direction_is_component {p : Period} (hh : 0<horizontal p) (e : ℍ) :
    (star (PeriodFrame.lift p)*e*PeriodFrame.lift p).imI=direction p e := by
  rw [conjugate_first,lift_carries hh]
  dsimp [direction,imaginary]; ring

/-- Polarizing the Pfaffian computes half the mixed wedge product in the
same convention as half the wedge square. -/
def mixedPf (F : ℍ → C2 → C2 → ℝ) (i j : Fin 3) (v : Fin 4 → C2) :=
  (pf (F (component i+component j)) v - pf (F (component i)) v-pf (F (component j)) v)/2

private theorem comp_norm (i : Fin 3) : Quaternion.normSq (component i)=1 := by
  fin_cases i <;> simp (config := {decide:=true}) [component,imaginary,Quaternion.normSq_def']

private theorem comp_cross (i j : Fin 3) :
    Quaternion.normSq (component i+component j)=2+2*(if i=j then (1:ℝ) else 0) := by
  fin_cases i <;> fin_cases j <;> simp (config := {decide:=true}) [component,imaginary,Quaternion.normSq_def'] <;> norm_num

namespace Marking

theorem linear (M : Marking) {e : ℍ} (he : e.re=0) (y : Resolved) (v w : SurfaceTangent y) :
    M.form e y v w=e.imI*M.form (component 0) y v w+
      e.imJ*M.form (component 1) y v w+e.imK*M.form (component 2) y v w := by
  have hfield (i : ChartIndex) (x u v : C2) :
      M.field e i x u v=e.imI*M.field (component 0) i x u v+
        e.imJ*M.field (component 1) i x u v+e.imK*M.field (component 2) i x u v := by
    cases i with
    | window t => simpa only [field,star_one,one_mul,mul_one] using reference_linear M.scale (.window t) 1 e he x u v
    | cap b s =>
      obtain ⟨t,z,A,_,h⟩ := M.cap_transport b s x
      simp only [h]
      exact reference_linear M.scale (.cap b t) M.rotation e he z _ _
  exact hfield _ _ _ _

theorem form_shift (M : Marking) {e : ℍ} (he : e.re=0) (b : Tip) (y : Resolved) (v w : SurfaceTangent y) :
    M.form e (resolvedShift b y) (mfderiv complexModel complexModel (resolvedShift b) y v)
      (mfderiv complexModel complexModel (resolvedShift b) y w)=M.form e y v w := by
  let F := M.scale.frame y
  have hf := M.scale.frame_active y
  have hg : resolvedShift b y∈(F.shift b).index.active M.scale.S := (F.index.active_shift _ _ _).2 hf
  rw [M.form_in_frame he (F.shift b) hg,M.form_in_frame he F hf,F.shifted_components,F.shifted_components]
  have hx (i : ChartIndex) (x : C2) : M.field e (i.shifted b) x=M.field e i x := by cases i <;> rfl
  change M.field e (F.index.shifted b) F.parameter.val _ _=_
  rw [hx]

theorem wedge_matrix (M : Marking) {p : Period} (hh : 0<horizontal p) (hM : M.rotation=PeriodFrame.lift p)
    (b : Tip) (s : Bool) (x : C2) :
    ∃ A : C2 ≃L[ℝ] C2, ∀ i j : Fin 3,
      4*mixedPf (fun e => M.field e (.cap b s) x) i j (A ∘ oriented)=
      (if i=j then 1 else 0)+(capD M.scale.a M.scale.S x-1)*(p i/magnitude p)*(p j/magnitude p) := by
  obtain ⟨A,h⟩ := M.cap_wedge b s x
  refine ⟨A,fun i j => ?_⟩
  have hi := h (component i) rfl
  have hj := h (component j) rfl
  have hij := h (component i+component j) (by simp [component,imaginary])
  rw [hM,frame_component hh,comp_norm] at hi hj
  rw [hM,mul_add,add_mul,Quaternion.imI_add,frame_component hh,frame_component hh,comp_cross] at hij
  unfold mixedPf
  linear_combination (hij-hi-hj)/2

/-- The trace of the raw wedge matrix in this normalization is D+2. -/
theorem wedge_trace (M : Marking) {p : Period} (hh : 0<horizontal p) (hM : M.rotation=PeriodFrame.lift p)
    (b : Tip) (s : Bool) (x : C2) :
    ∃ A : C2 ≃L[ℝ] C2, (∑ i : Fin 3, 4*mixedPf (fun e => M.field e (.cap b s) x) i i (A ∘ oriented))=
      capD M.scale.a M.scale.S x+2 := by
  obtain ⟨A,h⟩ := M.wedge_matrix hh hM b s x
  refine ⟨A,?_⟩
  have hm : 0<magnitude p := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))
  have hsum : p 0^2+p 1^2+p 2^2=(magnitude p)^2 := by rw [magnitude_sq,horizontal_sq]
  simp only [h,if_true,Fin.sum_univ_succ,Fin.succ_zero_eq_one,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  rw [show (1:Fin 2).succ=(2:Fin 3) from rfl]
  field_simp [hm.ne']
  linear_combination (capD M.scale.a M.scale.S x-1)*hsum

end Marking
end Ricci5.Kummer.Forms
