import Ricci5.EguchiHansonFrameHessian
import Ricci5.EguchiHansonLeftForm

/-! Divergence of an endomorphism, with signs fixed by the adapted
connection. Covariantly differentiating its divergence contracts the
corrected Hessian, including the connection on the direction index. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

abbrev VField := Space4 → Space4
abbrev VD (V : VField) (x : Space4) := ∀ k, DifferentiableAt ℝ (fun y => V y k) x

def dir (a : ℝ) (i : Fin 4) (f : Space4 → ℝ) (x : Space4) :=
  fderiv ℝ f x (frameDirection a x i)

def delta (a : ℝ) (H : Field) (x : Space4) : Space4 := fun k => ∑ j, frameNabla a H j x k j

def vecNabla (a : ℝ) (V : VField) (i : Fin 4) (x : Space4) : Space4 :=
  (fun k => dir a i (fun y => V y k) x)+frameConnection a (x 0) i *ᵥ V x

def divergence (a : ℝ) (V : VField) (x : Space4) := ∑ i, vecNabla a V i x i

theorem dir_mul (a : ℝ) (i : Fin 4) {f g : Space4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir a i (fun y => f y*g y) x=dir a i f x*g x+f x*dir a i g x := by
  simp only [dir,fderiv_fun_mul hf hg,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem dir_sum (a : ℝ) (i : Fin 4) {ι : Type*} [Fintype ι] {f : ι → Space4 → ℝ}
    (h : ∀ j, DifferentiableAt ℝ (f j) x) :
    dir a i (fun y => ∑ j, f j y) x=∑ j,dir a i (f j) x := by
  simp only [dir,fderiv_fun_sum (fun j _ => h j),ContinuousLinearMap.sum_apply]

theorem frame_skew (a r : ℝ) (i : Fin 4) :
    (frameConnection a r i)ᵀ= -frameConnection a r i := by
  obtain ⟨v,h⟩ := LeftForm.frame a r i
  rw [h]
  funext b k
  fin_cases b <;> fin_cases k <;> simp [quaternionMatrix]

theorem delta_diff (ha : 0<a) (hx : x∈chart a) {H : Field} (h : C2 H x) : VD (delta a H) x :=
  fun k => DifferentiableAt.fun_sum (fun j _ => nabla_diff ha hx h j k j)

theorem cancel_slots (W : Mat4) (s : Wᵀ= -W) (N : Fin 4 → Mat4) (k : Fin 4) :
    (∑ j, (N j*W) k j)+(∑ j, (∑ l, W l j • N l) k j)=0 := by
  have e (j l) : W j l= -W l j := congrArg (fun M : Mat4 => M l j) s
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm (f:=fun j l => W l j*N l k j),←Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun l _ => by rw [e j l]; ring

theorem delta_derivative (ha : 0<a) (hx : x∈chart a) {H : Field} (h : C2 H x) (i k : Fin 4) :
    vecNabla a (delta a H) i x k=divGradient (hess a H x) k i := by
  let W := frameConnection a (x 0) i
  let N := frameNabla a H
  have e : (W *ᵥ delta a H x) k=∑ j, (W*N j x) k j := by
    simp only [Matrix.mulVec,dotProduct,delta,Finset.mul_sum,Matrix.mul_apply,N]
    exact Finset.sum_comm
  have d : dir a i (fun y => delta a H y k) x=∑ j, dir a i (fun y => N j y k j) x :=
    dir_sum a i (f:=fun j y => N j y k j) (fun j => nabla_diff ha hx h j k j)
  change dir a i (fun y => delta a H y k) x+(W *ᵥ delta a H x) k=_
  rw [e,d]
  have z := cancel_slots W (frame_skew a (x 0) i) (fun j => N j x) k
  change _=∑ j, (frameNabla a (N j) i x-∑ l, W l j • N l x) k j
  simp only [frameNabla,Matrix.sub_apply,Matrix.add_apply,Matrix.of_apply,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,dir,W] at *
  linarith only [z]

end Ricci5.EguchiHanson.AngularForms.FrameJet
