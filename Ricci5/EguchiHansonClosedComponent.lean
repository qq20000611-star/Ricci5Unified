import Ricci5.EguchiHansonPulledForm
import Ricci5.EguchiHansonCyclic
import Ricci5.EguchiHansonKernelDivergence

/-! Coclosedness implies closedness in the original Euler coordinates,
without an assumed commutation rule for a frame change. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

variable {H : Field}

theorem pulled_closed (ha : 0<a) (hx : x∈chart a) (h : FD H x)
    (l : ∀ᶠ z in 𝓝 x, LeftForm (H z)) (z : delta a H x=0) :
    Cyclic (fun p => matPartial (pulledForm a H) p x) := by
  have c : Cyclic (fun p => frameNabla a H p x) :=
    cyclic_of_trace _ (LeftForm.nabla a l) (fun k => congrFun z k)
  have e (p) : matPartial (pulledForm a H) p x=
      directed (fun i => frameNabla a H i x) (co a x) p+
       (extra a x (H x) p-(extra a x (H x) p)ᵀ) := by
    rw [pulled_deriv ha hx h l.self_of_nhds,cov_in_frame ha hx]
    rfl
  intro p q r
  simp only [e,Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply]
  linarith only [c.directed (co a x) p q r,extra_symm ha hx (H x) p q r,
    extra_symm ha hx (H x) q r p,extra_symm ha hx (H x) r p q]

theorem pulled_skew (a : ℝ) (l : LeftForm (H x)) : (pulledForm a H x)ᵀ= -pulledForm a H x := by
  simp only [pulledForm,Matrix.transpose_mul,Matrix.transpose_transpose,left_skew l,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

theorem partial_skew (a : ℝ) (l : ∀ᶠ z in 𝓝 x, LeftForm (H z)) (p i j : Fin 4) :
    matPartial (pulledForm a H) p x j i= -matPartial (pulledForm a H) p x i j := by
  have e : (fun y => pulledForm a H y j i)=ᶠ[𝓝 x](fun y => -pulledForm a H y i j) :=
    l.mono fun y hy => congrArg (fun M : Mat4 => M i j) (pulled_skew a hy)
  simp only [matPartial,Matrix.of_apply,partialDeriv,e.fderiv_eq,fderiv_fun_neg,
    ContinuousLinearMap.neg_apply]

theorem KernelComponent.closed (h : KernelComponent a H) (ha : 0<a)
    {y : EulerShell} (m : y∈regularBox a) :
    Cyclic (fun p => matPartial (pulledForm a H) p (coords y)) :=
  pulled_closed ha (coords_chart m) (FD_of_C2 (h.smooth y m)) (h.left y m) (h.div_zero ha y m)

end Ricci5.EguchiHanson.AngularForms.FrameJet
