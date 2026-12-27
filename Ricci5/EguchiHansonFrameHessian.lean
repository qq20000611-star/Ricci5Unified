import Ricci5.EguchiHansonFrameProduct
import Ricci5.EguchiHansonFrameChange
import Ricci5.EguchiHansonFrameRegularity

/-! The covariant Hessian and its skew part, derived from the actual
adapted connection. No formal jet or prescribed commutator is required. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

def hess (a : ℝ) (H : Field) (x : Space4) (i j : Fin 4) : Mat4 :=
  frameNabla a (frameNabla a H j) i x-∑ l, frameConnection a (x 0) i l j • frameNabla a H l x

theorem frame_trace (a : ℝ) (H : Field) (x : Space4) :
    (∑ i, hess a H x i i)=frameRoughLaplacian a H x := rfl

theorem transport (ha : 0<a) (hx : x∈chart a) (N : Fin 4 → Mat4) (p q : Fin 4) :
    (∑ j, co a x j q • ∑ i, co a x i p • ∑ l, frameConnection a (x 0) i l j • N l)=
     ∑ l, (∑ j, conn a p x l j*co a x j q) • N l := by
  have part (j : Fin 4) :
      (∑ i, co a x i p • ∑ l, frameConnection a (x 0) i l j • N l)=
       ∑ l, conn a p x l j • N l := by
    simp only [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_smul]
    rw [←co_action ha hx]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [part]
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,mul_comm]

theorem hess_coordinates (ha : 0<a) (hx : x∈chart a) {H : Field} (h : C2 H x) (p q : Fin 4) :
    push (co a x) (hess a H x) p q=
      cov (conn a) (cov (conn a) H q) p x-∑ l, correction a x l p q • frameNabla a H l x := by
  rw [cov_twice ha hx (nabla_diff ha hx h)]
  simp only [push,hess,smul_sub,Finset.sum_sub_distrib,correction,add_smul,Finset.sum_add_distrib]
  rw [transport ha hx (fun l => frameNabla a H l x)]
  abel

theorem ricci (ha : 0<a) (hx : x∈chart a) {H : Field} (h : C2 H x) :
    RicciIdentity a (x 0) (H x) (hess a H x) := by
  refine push_inj ha hx (A:=fun i j => hess a H x i j-hess a H x j i)
    (B:=fun i j => Rframe a (x 0) i j*H x-H x*Rframe a (x 0) i j) ?_
  intro p q
  rw [push_skew,push_comm,push_curvature ha hx,hess_coordinates ha hx h,hess_coordinates ha hx h]
  simp_rw [symmetric ha hx _ p q]
  rw [sub_sub_sub_cancel_right,coordinate_ricci h (conn_diff ha hx.1)]

end Ricci5.EguchiHanson.AngularForms.FrameJet
