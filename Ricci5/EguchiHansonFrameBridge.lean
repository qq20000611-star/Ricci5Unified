import Ricci5.EguchiHansonThreeModes
import Ricci5.EguchiHansonTensorModes

/-! The actual change from the oriented quaternion frame to the
Maurer–Cartan frame used for tensorLichnerowicz. -/
noncomputable section
open Matrix Set
open scoped Quaternion InnerProductSpace
namespace Ricci5.EguchiHanson.Link
open AngularForms PeriodForm Ricci5.PeriodMoments.QuaternionFrame

def transition (ψ : ℝ) : Mat4 :=
  !![1,0,0,0; 0,-Real.cos ψ,Real.sin ψ,0; 0,Real.sin ψ,Real.cos ψ,0; 0,0,0,1]

theorem transition_coframe {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) :
    transition (x 3)*Matrix.of (orientedCoframe a x)=Matrix.of (adaptedForm a x) := by
  funext i j
  obtain ⟨e,f,g,h⟩ := adapted_rotation ha hx j
  fin_cases i <;> simp (config:={decide:=true}) [transition,orientedCoframe,
    Matrix.mul_apply,Fin.sum_univ_four,e,f,g,h]

theorem transition_symm (ψ : ℝ) : (transition ψ)ᵀ=transition ψ := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem transition_square (ψ : ℝ) : transition ψ*transition ψ=1 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp (config:={decide:=true}) [transition,Matrix.mul_apply,
    Fin.sum_univ_four] <;> nlinarith [Real.sin_sq_add_cos_sq ψ]

def entries (C : Columns) : Mat4 := Matrix.of fun i j => ⟪C j,frame i⟫_ℝ

theorem entries_smul (t : ℝ) (C : Columns) : entries (t • C)=t • entries C := by
  funext i j
  change ⟪t • C j,frame i⟫_ℝ=t*⟪C j,frame i⟫_ℝ
  rw [real_inner_smul_left]

theorem entries_add (C D : Columns) : entries (C+D)=entries C+entries D := by
  funext i j
  exact inner_add_left (C j) (D j) (frame i)

theorem entries_sub (C D : Columns) : entries (C-D)=entries C-entries D := by
  funext i j
  exact inner_sub_left (C j) (D j) (frame i)

def coefficientsK : Fin 3 → Mat4 :=
  ![!![0,0,-1,0; 0,0,0,-1; -1,0,0,0; 0,-1,0,0],
    !![0,1,0,0; 1,0,0,0; 0,0,0,-1; 0,0,-1,0],
    !![-1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,-1]]

set_option maxHeartbeats 1600000 in
theorem entries_K (k : Fin 3) : entries (mode k (frame 3))=coefficientsK k := by
  funext i j
  change ⟪frame k.succ*(frame j*frame 3),frame i⟫_ℝ=_
  rw [Quaternion.inner_def,show frame 3=(⟨0,0,0,1⟩:ℍ) from rfl]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [coefficientsK,frame,Quaternion.re_mul,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]

end Ricci5.EguchiHanson.Link
