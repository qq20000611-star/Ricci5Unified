import Ricci5.EguchiHansonCommutatorTrace

/-! Pointwise Weitzenböck identity on the left quaternion summand.
For a second covariant jet satisfying the Ricci identity the curvature
term enters with coefficient +2 in the rough Laplacian convention. -/
noncomputable section
open Matrix
namespace Ricci5.EguchiHanson.AngularForms
open LocalMetric

def LeftForm (P : Mat4) : Prop := ∃ v, P=quaternionMatrix v

theorem column_polar {P H : Mat4} (p : LeftForm P) (h : LeftForm H) (i j : Fin 4) :
    colDot P H i j+colDot P H j i=if i=j then contract P H/2 else 0 := by
  obtain ⟨x,rfl⟩ := p
  obtain ⟨y,rfl⟩ := h
  fin_cases i <;> fin_cases j <;>
    simp (config:={decide:=true}) [contract,colDot,quaternionMatrix,Fin.sum_univ_four,Fin.ext_iff,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring

theorem diagonal_trace {B : SecondJet} {P : Mat4}
    (p : LeftForm P) (h : ∀ i j, LeftForm (B i j)) :
    (∑ i, ∑ j, colDot P (B i j) i j)+(∑ i, ∑ j, colDot P (B i j) j i)=
      (∑ i, contract P (B i i))/2 := by
  rw [←Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  simp_rw [column_polar p (h _ _)]
  simp

theorem contract_sum {ι : Type*} [Fintype ι] (P : Mat4) (f : ι → Mat4) :
    contract P (∑ i, f i)=∑ i, contract P (f i) := by
  unfold contract colDot
  simp only [Matrix.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i k => ∑ j, P j k*f i j k)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem contract_plus (P A H : Mat4) :
    contract P (A+2 • H)=contract P A+2*contract P H := by
  simp only [contract,colDot,Matrix.add_apply,two_smul,mul_add,Finset.sum_add_distrib]
  ring

def divGradient (B : SecondJet) : Mat4 := Matrix.of fun k i => ∑ j, B i j k j

theorem weitzenbock {a r : ℝ} {H : Mat4} {B : SecondJet} {P : Mat4}
    (p : LeftForm P) (left : ∀ i j, LeftForm (B i j))
    (h : RicciIdentity a r H B) :
    contract P ((∑ i, B i i)+2 • curvatureAction a r H)=4*contract P (divGradient B) := by
  have d : contract P (divGradient B)=∑ i, ∑ j, colDot P (B i j) i j := by
    simp only [contract,divGradient,colDot,Matrix.of_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [contract_plus,contract_sum,d]
  linarith only [diagonal_trace p left,exchanged_trace h P]

end Ricci5.EguchiHanson.AngularForms
