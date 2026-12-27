import Ricci5.EguchiHansonSquarePair

/-! Linearity of the geometric first- and second-order operators on actual
regular fields, with equality required only inside the regular chart. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
open Ricci5.EguchiHanson.Link
variable {a : ℝ} {P H : Field}

variable {x : Space4}

theorem nabla_add_field (a : ℝ) (p : FD P x) (h : FD H x) (i : Fin 4) :
    frameNabla a (P+H) i x=frameNabla a P i x+frameNabla a H i x := by
  funext b k
  simp only [frameNabla,Pi.add_apply,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,
    Matrix.sub_apply,Matrix.of_apply,fderiv_fun_add (p b k) (h b k),ContinuousLinearMap.add_apply]
  ring

theorem nabla_smul_field (a d : ℝ) (p : FD P x) (i : Fin 4) :
    frameNabla a (d • P) i x=d • frameNabla a P i x := by
  have e := nabla_scale a (f:=fun _ => d) (differentiableAt_const _) p i
  simpa only [dir,fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.zero_apply,zero_smul,zero_add] using! e

def combine (d e : ℝ) (P H : Field) := d • P+e • H

theorem nabla_combine (a d e : ℝ) (p : FD P x) (h : FD H x) (i : Fin 4) :
    frameNabla a (combine d e P H) i x=d • frameNabla a P i x+e • frameNabla a H i x := by
  have dp : FD (d • P) x := FD_scale (f:=fun _ => d) (differentiableAt_const _) p
  have dh : FD (e • H) x := FD_scale (f:=fun _ => e) (differentiableAt_const _) h
  rw [combine,nabla_add_field a dp dh,nabla_smul_field a d p,nabla_smul_field a e h]

theorem delta_combine (a d e : ℝ) (p : FD P x) (h : FD H x) (k : Fin 4) :
    delta a (combine d e P H) x k=d*delta a P x k+e*delta a H x k := by
  simp only [delta,nabla_combine a d e p h,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]

theorem lich_combine (ha : 0<a) (m : x∈chart a) (d e : ℝ) (p : C2 P x) (h : C2 H x) :
    tensorLichnerowicz a (combine d e P H) x=
      d • tensorLichnerowicz a P x+e • tensorLichnerowicz a H x := by
  have g (i : Fin 4) : frameNabla a (combine d e P H) i=ᶠ[𝓝 x]
      combine d e (frameNabla a P i) (frameNabla a H i) := by
    filter_upwards [C2_near p,C2_near h] with y py hy
    exact nabla_combine a d e (FD_of_C2 py) (FD_of_C2 hy) i
  have t (i) : frameNabla a (frameNabla a (combine d e P H) i) i x=
      d • frameNabla a (frameNabla a P i) i x+e • frameNabla a (frameNabla a H i) i x := by
    rw [frameNabla_germ a (g i),nabla_combine a d e (nabla_diff ha m p i) (nabla_diff ha m h i)]
  have b : combine d e P H x=d • P x+e • H x := rfl
  simp only [tensorLichnerowicz,frameRoughLaplacian,t,b,
    nabla_combine a d e (FD_of_C2 p) (FD_of_C2 h),curvatureAction_formula,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,two_smul,smul_add,
    smul_sub,Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [smul_comm d (frameConnection a (x 0) _ _ _),smul_comm e (frameConnection a (x 0) _ _ _),
    smul_comm d (eigenvalue a _ _),smul_comm e (eigenvalue a _ _)]
  abel

theorem nabla_nil (a : ℝ) (i : Fin 4) : frameNabla a (0 : Field) i=0 := by
  funext y b k
  simp [frameNabla]

theorem lich_nil (a : ℝ) (x : Space4) : tensorLichnerowicz a (0 : Field) x=0 := by
  simp [tensorLichnerowicz,frameRoughLaplacian,nabla_nil,curvatureAction_formula]

end Ricci5.EguchiHanson.AngularForms.FrameJet
