import Ricci5.EguchiHansonRicciFlat

/-! The algebraic curvature term of the tensor heat operator on the
regular Eguchi--Hanson chart, with both indices contracted from Riemann. -/
noncomputable section
open Matrix Function Set
namespace Ricci5.EguchiHanson.AngularForms
open PeriodForm LocalMetric

def adaptedCurvature (a r : ℝ) (u v : Space4) : Mat4 :=
  quaternionMatrix fun n => eigenvalue a n r*plusPair n u v

/-- Changing the two curvature input directions and the vector frame
recovers the curvature of the original coordinate Levi-Civita connection. -/
theorem adaptedCurvature_chart {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (i j : Fin 4) :
    let E := Matrix.of (adaptedForm a x)
    E*connectionCurvatureMatrix (gammaMatrix (metric a)) x i j=
      adaptedCurvature a (x 0) (fun k => E k i) (fun k => E k j)*E := by
  dsimp only
  rw [riemann_in_adapted_frame ha hx]
  have e (n : Fin 3) : positiveTwo a x n i j=
      plusPair n (fun k => adaptedForm a x k i) (fun k => adaptedForm a x k j) := by
    unfold positiveTwo plusPair wedge; ring
  simp only [adaptedCurvature,e,Matrix.of_apply]

def curvatureAction (a r : ℝ) (H : Mat4) : Mat4 :=
  Matrix.of fun i j => ∑ k, ∑ l, (adaptedCurvature a r (Pi.single j 1) (Pi.single l 1)) i k * H k l

theorem curvatureAction_formula (a r : ℝ) (H : Mat4) :
    curvatureAction a r H=∑ n, eigenvalue a n r • (generator n*H*generator n) := by
  have entry (i j : Fin 4) (n : Fin 3) : plusPair n (Pi.single i 1) (Pi.single j 1)=generator n j i := by
    rw [plusPair_dot,single_dotProduct,one_mul,Matrix.mulVec_single_one]; rfl
  funext i j
  have term (n : Fin 3) : (∑ k,∑ l,(eigenvalue a n r*generator n l j*generator n i k)*H k l)=
      eigenvalue a n r*(generator n*H*generator n) i j := by
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => by ring))
  simp only [curvatureAction,Matrix.of_apply,adaptedCurvature,quaternion_sum,entry,Fin.sum_univ_three,
    Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,add_mul,Finset.sum_add_distrib,term]

/-- Right multiplication by an imaginary quaternion commutes with the
connection and curvature matrices, which are left multiplications. -/
def rightQuaternion (v : Fin 3 → ℝ) : Mat4 :=
  !![0,-v 0,-v 1,-v 2; v 0,0,v 2,-v 1; v 1,-v 2,0,v 0; v 2,v 1,-v 0,0]

theorem right_commutes (u v : Fin 3 → ℝ) :
    quaternionMatrix u*rightQuaternion v=rightQuaternion v*quaternionMatrix u := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix,rightQuaternion,Matrix.mul_apply,Fin.sum_univ_four] <;> ring

theorem curvatureAction_parallel_factor (a r : ℝ) (v : Fin 3 → ℝ) (H : Mat4) :
    curvatureAction a r (rightQuaternion v*H)=rightQuaternion v*curvatureAction a r H := by
  rw [curvatureAction_formula,curvatureAction_formula,Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun n _ => by
    simp only [Matrix.mul_smul]
    rw [←Matrix.mul_assoc (generator n),show generator n*rightQuaternion v=rightQuaternion v*generator n from right_commutes _ _]
    simp only [Matrix.mul_assoc])

set_option maxHeartbeats 1000000 in
private theorem anti (u v : Fin 3 → ℝ) : quaternionMatrix u*quaternionMatrix v+quaternionMatrix v*quaternionMatrix u=
    (-(2*(u ⬝ᵥ v))) • (1:Mat4) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix,Matrix.mul_apply,Fin.sum_univ_four,dotProduct,
    Fin.sum_univ_three,Matrix.one_apply,Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring

theorem generator_sandwich (m n : Fin 3) : generator m*generator n*generator m=
    if m=n then -generator n else generator n := by
  by_cases hn : m=n
  · subst m; rw [if_pos rfl,generator_square,Matrix.neg_mul,Matrix.one_mul]
  · rw [if_neg hn]
    have en (j : Fin 3) : (fun k : Fin 3 => if k=j then (1:ℝ) else 0)=Pi.single j (1:ℝ) := by
      funext k; simp [Pi.single_apply,eq_comm]
    have az := anti (Pi.single m 1) (Pi.single n 1)
    rw [single_dotProduct,Pi.single_eq_of_ne hn,mul_zero,mul_zero,neg_zero,zero_smul,←en m,←en n] at az
    change generator m*generator n+generator n*generator m=0 at az
    rw [eq_neg_of_add_eq_zero_left az,Matrix.neg_mul,Matrix.mul_assoc,generator_square,Matrix.mul_neg,Matrix.mul_one,neg_neg]

/-- The full symmetric-tensor curvature term has eigenvalue -2 λ_n on
each of the three directions obtained by multiplying the nth form by
a parallel complex structure. -/
theorem curvatureAction_mode (a r : ℝ) (v : Fin 3 → ℝ) (n : Fin 3) :
    curvatureAction a r (rightQuaternion v*generator n)=
      (-2*eigenvalue a n r) • (rightQuaternion v*generator n) := by
  rw [curvatureAction_parallel_factor,curvatureAction_formula]
  simp only [Fin.sum_univ_three,generator_sandwich]
  have e (u : ℝ) (A : Mat4) : u • (-A)=(-u) • A := by rw [smul_neg,neg_smul]
  fin_cases n <;> simp [eigenvalue,Fin.ext_iff,e,←add_smul]
  all_goals module

end Ricci5.EguchiHanson.AngularForms
