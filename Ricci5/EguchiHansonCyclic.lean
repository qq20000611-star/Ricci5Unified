import Ricci5.EguchiHansonFrameDivergence

/-! For jets of left quaternion matrices in four dimensions, vanishing
divergence implies the cyclic identity. The latter is tensorial. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

abbrev FirstSlot := Fin 4 → Mat4
def Cyclic (B : FirstSlot) := ∀ i j k, B i j k+B j k i+B k i j=0

set_option maxHeartbeats 1200000 in
theorem cyclic_of_trace (B : FirstSlot) (l : ∀ i, LeftForm (B i))
    (d : ∀ k, ∑ j, B j k j=0) : Cyclic B := by
  choose v h using l
  have d₀ := d 0
  have d₁ := d 1
  have d₂ := d 2
  have d₃ := d 3
  simp only [h,Fin.sum_univ_four,quaternionMatrix] at d₀ d₁ d₂ d₃
  simp [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] at d₀ d₁ d₂ d₃
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [h,quaternionMatrix,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;>
    linarith only [d₀,d₁,d₂,d₃]

def tri (B : FirstSlot) (u v w : Space4) :=
  ∑ i, ∑ j, ∑ k, u i*v j*w k*B i j k

theorem rotate (B : FirstSlot) (u v w : Space4) :
    (∑ i, ∑ j, ∑ k, u i*v j*w k*B j k i)=tri B v w u := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem cyclic_tri {B : FirstSlot} (h : Cyclic B) (u v w : Space4) :
    tri B u v w+tri B v w u+tri B w u v=0 := by
  have z : tri B w u v=∑ i, ∑ j, ∑ k, u i*v j*w k*B k i j := by
    unfold tri
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [z,←rotate B u v w]
  unfold Cyclic at h
  simp only [tri,←Finset.sum_add_distrib,←mul_add,h,mul_zero,Finset.sum_const_zero]

def directed (B : FirstSlot) (E : Mat4) (p : Fin 4) :=
  Eᵀ*(∑ i, E i p • B i)*E

theorem directed_tri (B : FirstSlot) (E : Mat4) (p q r : Fin 4) :
    directed B E p q r=tri B (fun i => E i p) (fun j => E j q) (fun k => E k r) := by
  simp only [directed,Matrix.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,tri]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Cyclic.directed {B : FirstSlot} (h : Cyclic B) (E : Mat4) :
    Cyclic (FrameJet.directed B E) := by
  intro p q r
  simp_rw [directed_tri]
  exact cyclic_tri h _ _ _

end Ricci5.EguchiHanson.AngularForms.FrameJet
