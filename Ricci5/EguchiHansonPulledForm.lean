import Ricci5.EguchiHansonFrameHessian
import Ricci5.EguchiHansonLeftForm

/-! The coordinate two-form of a left quaternion endomorphism.
Write the coframe derivative as the adapted connection term plus a
symmetric term. The latter disappears on antisymmetrization. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

def pulledForm (a : ℝ) (H : Field) (x : Space4) : Mat4 := (co a x)ᵀ*H x*co a x

def jac (a : ℝ) (x : Space4) (p : Fin 4) := matPartial (co a) p x+conn a p x*co a x
def extra (a : ℝ) (x : Space4) (P : Mat4) (p : Fin 4) := (jac a x p)ᵀ*P*co a x

theorem jac_symmetric (ha : 0<a) (hx : x∈chart a) (l p q : Fin 4) :
    jac a x p l q=jac a x q l p := symmetric ha hx l p q

theorem extra_symm (ha : 0<a) (hx : x∈chart a) (P : Mat4) (p q r : Fin 4) :
    extra a x P p q r=extra a x P q p r := by
  simp only [extra,Matrix.mul_apply,Matrix.transpose_apply]
  simp_rw [jac_symmetric ha hx _ p q]

theorem left_skew {P : Mat4} (h : LeftForm P) : Pᵀ= -P := by
  obtain ⟨v,rfl⟩ := h
  funext b k
  fin_cases b <;> fin_cases k <;> simp [quaternionMatrix]

theorem pulled_deriv_algebra (E P D W B : Mat4) (sw : Wᵀ= -W) (sp : Pᵀ= -P) :
    (Dᵀ*P+Eᵀ*B)*E+Eᵀ*P*D=
      Eᵀ*(B+W*P-P*W)*E+((D+W*E)ᵀ*P*E-((D+W*E)ᵀ*P*E)ᵀ) := by
  simp only [Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_transpose,sp,sw,
    Matrix.transpose_neg]
  noncomm_ring

variable {H : Field}

theorem pulled_diff (ha : 0<a) (hx : x∈chart a) (h : FD H x) :
    FD (pulledForm a H) x := by
  have dc : FD (co a) x := adapted_differentiable ha hx.1
  have dt : FD (fun y => (co a y)ᵀ) x := fun k j => dc j k
  exact matProd_diff (matProd_diff dt h) dc

theorem pulled_deriv (ha : 0<a) (hx : x∈chart a) (h : FD H x) (l : LeftForm (H x)) (p : Fin 4) :
    matPartial (pulledForm a H) p x=
      (co a x)ᵀ*cov (conn a) H p x*co a x+
      (extra a x (H x) p-(extra a x (H x) p)ᵀ) := by
  have dc : FD (co a) x := adapted_differentiable ha hx.1
  have dt : FD (fun y => (co a y)ᵀ) x := fun k j => dc j k
  have sw : (conn a p x)ᵀ= -conn a p x :=
    left_skew (show LeftForm (conn a p x) from ⟨fun n => rateForm a n x p,rfl⟩)
  unfold pulledForm
  rw [matPartial_mul (matProd_diff dt h) dc,matPartial_mul dt h]
  exact pulled_deriv_algebra _ _ (matPartial (co a) p x) _ (matPartial H p x) sw (left_skew l)

end Ricci5.EguchiHanson.AngularForms.FrameJet
