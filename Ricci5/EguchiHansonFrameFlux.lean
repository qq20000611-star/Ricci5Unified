import Ricci5.EguchiHansonFrameDivergence

/-! Leibniz rule and metric compatibility for the flux Pᵀ δH. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

variable {P H : Field} {V : VField}

def flux (P : Field) (V : VField) (x : Space4) := (P x)ᵀ *ᵥ V x

theorem flux_diff (p : FD P x) (v : VD V x) : VD (flux P V) x := by
  intro k
  simp only [flux,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  exact DifferentiableAt.fun_sum (fun j _ => (p j k).mul (v j))

theorem flux_rule (a : ℝ) (p : FD P x) (v : VD V x) (i : Fin 4) :
    vecNabla a (flux P V) i x=
      (frameNabla a P i x)ᵀ *ᵥ V x+(P x)ᵀ *ᵥ vecNabla a V i x := by
  let A : Mat4 := Matrix.of fun b k => dir a i (fun y => P y b k) x
  let u : Space4 := fun k => dir a i (fun y => V y k) x
  have prod : (fun k => dir a i (fun y => flux P V y k) x)=Aᵀ *ᵥ V x+(P x)ᵀ *ᵥ u := by
    funext k
    simp only [flux,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.add_apply,A,
      Matrix.of_apply,u]
    rw [dir_sum a i (f:=fun j y => P y j k*V y j) (fun j => (p j k).mul (v j))]
    simp_rw [dir_mul a i (p _ k) (v _)]
    rw [Finset.sum_add_distrib]
  let W := frameConnection a (x 0) i
  change (fun k => dir a i (fun y => flux P V y k) x)+W *ᵥ ((P x)ᵀ *ᵥ V x)=
    (A+W*P x-P x*W)ᵀ *ᵥ V x+(P x)ᵀ *ᵥ (u+W *ᵥ V x)
  rw [prod]
  have s : Wᵀ= -W := frame_skew _ _ _
  simp only [Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_mul,s,
    Matrix.mul_neg,Matrix.neg_mul,Matrix.add_mulVec,Matrix.sub_mulVec,
    Matrix.neg_mulVec,Matrix.mulVec_add,Matrix.mulVec_mulVec]
  abel

theorem flux_divergence (ha : 0<a) (hx : x∈chart a) (p : FD P x) (h : C2 H x) :
    divergence a (flux P (delta a H)) x=
      (delta a P x ⬝ᵥ delta a H x)+contract (P x) (divGradient (hess a H x)) := by
  unfold divergence
  simp_rw [flux_rule a p (delta_diff ha hx h)]
  simp only [Pi.add_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.sum_add_distrib,
    delta_derivative ha hx h,contract,colDot]
  congr 1
  simp only [delta,Finset.sum_mul]
  exact Finset.sum_comm

end Ricci5.EguchiHanson.AngularForms.FrameJet
