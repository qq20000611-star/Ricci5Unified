import Ricci5.EguchiHansonStationaryEquation

/-! Constant projections in the adapted frame. They recover the three
skew components of a horizontal trace-free tensor and of each of its
covariant derivatives. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms.FrameJet
variable {a : ℝ} {x : ℝ × Angle}
open AngularForms
variable {Q : Fin 3 → Coeff} {U B : Fin 3 → Family}

def projectVector (A : Mat4) : Fin 3 → Vec :=
  ![![(-A 0 0-A 1 1+A 2 2+A 3 3)/4,-(A 0 3+A 1 2)/2,(A 0 2-A 1 3)/2],
    ![(A 1 2-A 0 3)/2,(A 0 0-A 1 1+A 2 2-A 3 3)/4,(A 0 1+A 2 3)/2],
    ![(A 0 2+A 1 3)/2,(A 2 3-A 0 1)/2,(A 0 0-A 1 1-A 2 2+A 3 3)/4]]

def component (i : Fin 3) (A : Mat4) := quaternionMatrix (projectVector A i)

set_option maxHeartbeats 1200000 in
theorem project_sum (M : Fin 3 → Mat4) (l : ∀ i, LeftForm (M i)) (i : Fin 3) :
    component i (∑ j, rightQuaternion (tensorAxis j)*M j)=M i := by
  choose w hw using l
  let A := ∑ j, rightQuaternion (tensorAxis j)*M j
  have E (i j : Fin 4) : A i j=(∑ b, rightQuaternion (tensorAxis b)*M b) i j := rfl
  have e00 := E 0 0
  have e01 := E 0 1
  have e02 := E 0 2
  have e03 := E 0 3
  have e11 := E 1 1
  have e12 := E 1 2
  have e13 := E 1 3
  have e22 := E 2 2
  have e23 := E 2 3
  have e33 := E 3 3
  simp [hw,Fin.sum_univ_three,rightQuaternion,tensorAxis,signedAxis,quaternionMatrix,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] at e00 e01 e02 e03 e11 e12 e13 e22 e23 e33
  change component i A=M i
  rw [component,hw]
  congr 1
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [projectVector,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,e00,e01,e02,e03,e11,e12,e13,e22,e23,e33] <;> ring

variable {n : WithTop ℕ∞} {M : Field}

theorem project_smooth (d : ∀ k l, ContDiff ℝ n (fun p => M p k l)) (i : Fin 3) (j : Fin 3) :
    ContDiff ℝ n (fun p => projectVector (M p) i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [projectVector,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] <;> fun_prop

theorem component_smooth (d : ∀ k l, ContDiff ℝ n (fun p => M p k l))
    (i : Fin 3) (k l : Fin 4) : ContDiff ℝ n (fun p => component i (M p) k l) := by
  have h := project_smooth d i
  fin_cases k <;> fin_cases l <;> simp [component,quaternionMatrix,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;>
    first | exact contDiff_const | exact h _ | exact (h _).neg

theorem proj_chart (ha : 0<a) (h : ∀ i, CompactPair a (Q i) (U i) (B i))
    {p : Space4} (m : euler p∈regularBox a) (i : Fin 3) :
    component i (chartTensor a Q p)=representative a (Q i) p := by
  rw [chartTensor_eq ha h m]
  exact project_sum (fun j => representative a (Q j) p) (fun _ => rep_left _ _ _) i

theorem proj_derivative (ha : 0<a) (h : ∀ i, CompactPair a (Q i) (U i) (B i))
    {y : EulerShell} (m : y∈regularBox a) (d : ∀ i, C2 (representative a (Q i)) (coords y))
    (k : Fin 4) (i : Fin 3) : component i (frameNabla a (chartTensor a Q) k (coords y))=
      frameNabla a (representative a (Q i)) k (coords y) := by
  have c : Continuous euler := by unfold euler; fun_prop
  have g : chartTensor a Q=ᶠ[𝓝 (coords y)]rightSum tensorAxis (fun i => representative a (Q i)) := by
    have e : euler (coords y)∈regularBox a := m
    filter_upwards [c.continuousAt.eventually ((open_box a).mem_nhds e)] with p mp
    exact chartTensor_eq ha h mp
  let J (j) (p) := rightQuaternion (tensorAxis j)*representative a (Q j) p
  have DJ (j) : FD (J j) (coords y) :=
    matProd_diff (A:=fun _ => rightQuaternion (tensorAxis j)) (fun _ _ => differentiableAt_const _)
      (FD_of_C2 (d j))
  rw [frameNabla_germ a g]
  change component i (frameNabla a (fun p => ∑ j, J j p) k (coords y))=_
  rw [nabla_sum ha (coords_chart m) DJ]
  unfold J
  simp_rw [nabla_right ha (coords_chart m) (FD_of_C2 (d _))]
  exact project_sum (fun j => frameNabla a (representative a (Q j)) k (coords y))
    (fun j => LeftForm.nabla a (Eventually.of_forall (rep_left a (Q j))) k) i

end Ricci5.EguchiHanson.Link
