import Ricci5.EguchiHansonFrameDirections

/-! Transform the two covariant slots into Euler coordinates. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

def push (E : Mat4) (B : SecondJet) (p q : Fin 4) : Mat4 :=
  ∑ j, E j q • ∑ i, E i p • B i j

theorem recover (ha : 0<a) (hx : x∈chart a) (B : SecondJet) (i j : Fin 4) :
    ∑ p, frameDirection a x i p • ∑ q, frameDirection a x j q • push (co a x) B p q=B i j := by
  have inv (A : Fin 4 → Mat4) (k : Fin 4) :
      ∑ q, frameDirection a x k q • ∑ m, co a x m q • A m=A k := by
    simp only [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_smul,co_frame ha hx]
    simp [ite_smul]
  unfold push
  simp_rw [inv]
  
theorem push_inj (ha : 0<a) (hx : x∈chart a) {A B : SecondJet}
    (h : ∀ p q, push (co a x) A p q=push (co a x) B p q) (i j : Fin 4) : A i j=B i j := by
  rw [←recover ha hx A i j,←recover ha hx B i j]
  simp_rw [h]

theorem push_skew (E : Mat4) (B : SecondJet) (p q : Fin 4) :
    push E (fun i j => B i j-B j i) p q=push E B p q-push E B q p := by
  simp only [push,smul_sub,Finset.sum_sub_distrib,Finset.smul_sum,smul_smul]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [mul_comm]

theorem push_comm (E : Mat4) (R : SecondJet) (H : Mat4) (p q : Fin 4) :
    push E (fun i j => R i j*H-H*R i j) p q=push E R p q*H-H*push E R p q := by
  simp only [push,smul_sub,Finset.sum_sub_distrib,Finset.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul]

theorem push_curvature (ha : 0<a) (hx : x∈chart a) (p q : Fin 4) :
    push (co a x) (Rframe a (x 0)) p q=connectionCurvatureMatrix (conn a) x p q := by
  have entry (i j : Fin 4) (n : Fin 3) : plusPair n (Pi.single i 1) (Pi.single j 1)=generator n j i := by
    rw [plusPair_dot,single_dotProduct,one_mul,Matrix.mulVec_single_one]; rfl
  have f (n : Fin 3) :
      (∑ j, ∑ i, co a x j q • co a x i p • (eigenvalue a n (x 0)*generator n j i) • generator n)=
       (eigenvalue a n (x 0)*positiveTwo a x n p q) • generator n := by
    have e : positiveTwo a x n p q=plusPair n (fun k => co a x k p) (fun k => co a x k q) := by
      simp only [positiveTwo,plusPair,wedge,co,Matrix.of_apply]; ring
    rw [e,plusPair_dot]
    simp only [Matrix.mulVec,dotProduct,smul_smul,←Finset.sum_smul,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold conn
  rw [curvature_form_matrix ha hx.1]
  simp only [push,Rframe,adaptedCurvature,entry,quaternion_sum,Fin.sum_univ_three,smul_add,
    Finset.sum_add_distrib,Finset.smul_sum,f]

end Ricci5.EguchiHanson.AngularForms.FrameJet
