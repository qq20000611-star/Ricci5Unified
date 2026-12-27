import Ricci5.EguchiHansonFrameHessian
import Ricci5.EguchiHansonTensorModes

/-! The fixed right quaternion commutes with the full Lichnerowicz
operator on the regular chart. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

variable {H : Field}

theorem C2_near (h : C2 H x) : ∀ᶠ y in 𝓝 x, C2 H y :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => (h i j).eventually (by norm_num)

theorem FD_of_C2 (h : C2 H x) : FD H x := fun i j => (h i j).differentiableAt (by norm_num)

theorem nabla_of_cov (ha : 0<a) (hx : x∈chart a) (A : Field) (i : Fin 4) :
    frameNabla a A i x=∑ q, frameDirection a x i q • cov (conn a) A q x := by
  simp_rw [cov_in_frame ha hx]
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,co_frame ha hx]
  simp [ite_smul]

set_option maxHeartbeats 950000 in
theorem cov_right (a : ℝ) (h : FD H x) (v : Fin 3 → ℝ) (q : Fin 4) :
    cov (conn a) (fun y => rightQuaternion v*H y) q x=
      rightQuaternion v*cov (conn a) H q x := by
  have dc : FD (fun _ => rightQuaternion v) x := fun _ _ => differentiableAt_const _
  have z : matPartial (fun _ => rightQuaternion v) q x=0 := by
    funext b k
    simp [matPartial,partialDeriv]
  have commute : conn a q x*rightQuaternion v=rightQuaternion v*conn a q x := right_commutes (fun n => rateForm a n x q) v
  unfold cov
  rw [matPartial_mul dc h,z,Matrix.zero_mul,zero_add,←Matrix.mul_assoc (conn a q x),commute]
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_assoc]

theorem nabla_right (ha : 0<a) (hx : x∈chart a) (h : FD H x) (v : Fin 3 → ℝ) (i : Fin 4) :
    frameNabla a (fun y => rightQuaternion v*H y) i x=rightQuaternion v*frameNabla a H i x := by
  rw [nabla_of_cov ha hx,nabla_of_cov ha hx]
  simp only [cov_right a h,Matrix.mul_sum,Matrix.mul_smul]

theorem lich_right (ha : 0<a) (hx : x∈chart a) (h : C2 H x) (v : Fin 3 → ℝ) :
    tensorLichnerowicz a (fun y => rightQuaternion v*H y) x=
      rightQuaternion v*tensorLichnerowicz a H x := by
  have d (i : Fin 4) : frameNabla a (fun y => rightQuaternion v*H y) i=ᶠ[𝓝 x]
      (fun y => rightQuaternion v*frameNabla a H i y) := by
    filter_upwards [(isOpen_chart a).mem_nhds hx,C2_near h] with y hy hC
    exact nabla_right ha hy (FD_of_C2 hC) v i
  have f (i : Fin 4) :
      frameNabla a (frameNabla a (fun y => rightQuaternion v*H y) i) i x=
        rightQuaternion v*frameNabla a (frameNabla a H i) i x := by
    rw [frameNabla_germ a (d i),nabla_right ha hx (nabla_diff ha hx h i)]
  simp only [tensorLichnerowicz,frameRoughLaplacian,curvatureAction_parallel_factor,f,
    nabla_right ha hx (FD_of_C2 h),Matrix.mul_sum,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_add,two_smul]

end Ricci5.EguchiHanson.AngularForms.FrameJet
