import Ricci5.EguchiHansonCoordinateJet
import Ricci5.EguchiHansonWeitzenbockAlgebra

/-! Switching the direction of covariant differentiation between the
Euler coordinate basis and the actual adapted orthonormal frame. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm

def co (a : ℝ) (x : Space4) : Mat4 := Matrix.of (adaptedForm a x)
def conn (a : ℝ) := quaternionConnection (rateForm a)

theorem conn_eq (a : ℝ) (y : Space4) (i b k : Fin 4) :
    conn a i y b k=connectionForms a y b k i := by
  fin_cases b <;> fin_cases k <;> rfl

theorem conn_diff {a : ℝ} {x : Space4} (ha : 0<a) (hr : a<x 0) (i b k : Fin 4) :
    DifferentiableAt ℝ (fun y => conn a i y b k) x := by
  have dA (n : Fin 3) : DifferentiableAt ℝ (fun y => rateForm a n y i) x := by
    have d : DifferentiableAt ℝ (rate a n ∘ (fun y : Space4 => y 0)) x :=
      DifferentiableAt.comp (g:=rate a n) (f:=fun y : Space4 => y 0) x
        (rate_derivative ha hr n).differentiableAt (differentiableAt_apply (𝕜:=ℝ) (0 : Fin 4) x)
    exact d.mul (adapted_differentiable ha hr n.succ i)
  fin_cases b <;> fin_cases k <;>
    simp only [conn,quaternionConnection,quaternionMatrix,Matrix.of_apply] <;>
    first | exact differentiableAt_const _ | exact dA _ | exact (dA _).neg


variable {a : ℝ} {x : Space4}

theorem invert (ha : 0<a) (hx : x∈chart a) : IsUnit (co a x).det := by
  have h := (metric_posDef ha hx).det_pos.ne'
  rw [adapted_metric ha hx,Matrix.det_mul,Matrix.det_transpose] at h
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp h).1

theorem co_frame (ha : 0<a) (hx : x∈chart a) (i k : Fin 4) :
    ∑ p, frameDirection a x i p * co a x k p=if k=i then 1 else 0 := by
  have e := congrFun (adapted_frameDirection ha hx i) k
  simpa only [Matrix.mulVec,dotProduct,Pi.single_apply,co,mul_comm] using e

theorem frame_co (ha : 0<a) (hx : x∈chart a) (p q : Fin 4) :
    ∑ i, co a x i p * frameDirection a x i q=if q=p then 1 else 0 := by
  have e := congrArg (fun A : Mat4 => A q p) (Matrix.nonsing_inv_mul (co a x) (invert ha hx))
  simp only [frameDirection,Matrix.mulVec_single_one]
  simpa only [Matrix.mul_apply,Matrix.one_apply,mul_comm,co,Matrix.col,Matrix.transpose_apply] using! e

theorem co_action (ha : 0<a) (hx : x∈chart a) (p : Fin 4) :
    ∑ i, co a x i p • frameConnection a (x 0) i=conn a p x := by
  simp_rw [←frameConnection_chart ha hx]
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,frame_co ha hx]
  simp [ite_smul,conn]

theorem co_directions (ha : 0<a) (hx : x∈chart a) (p : Fin 4) :
    ∑ i, co a x i p • frameDirection a x i=Pi.single p 1 := by
  ext q
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,frame_co ha hx,Pi.single_apply]

theorem cov_in_frame (ha : 0<a) (hx : x∈chart a) (H : Field) (p : Fin 4) :
    cov (conn a) H p x=∑ i, co a x i p • frameNabla a H i x := by
  simp only [frameNabla,smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp_rw [←Matrix.smul_mul _ _ (H x),←Matrix.mul_smul (H x)]
  rw [←Finset.sum_mul,←Finset.mul_sum,co_action ha hx]
  have d : (∑ i, co a x i p • (Matrix.of fun k l =>
      fderiv ℝ (fun y => H y k l) x (frameDirection a x i)))=matPartial H p x := by
    funext k l
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,matPartial,partialDeriv]
    rw [←co_directions ha hx p,map_sum]
    simp only [map_smul]
  rw [d]
  rfl

end Ricci5.EguchiHanson.AngularForms.FrameJet
