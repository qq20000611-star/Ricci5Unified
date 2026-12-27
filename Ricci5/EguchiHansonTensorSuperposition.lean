import Ricci5.EguchiHansonParallelLichnerowicz

/-! Linearity on genuine C² fields. The right quaternion factors
are fixed in the adapted frame. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

variable {B : Fin 3 → Field}

theorem nabla_sum (ha : 0<a) (m : x∈chart a) (d : ∀ j, FD (B j) x) (i : Fin 4) :
    frameNabla a (fun y => ∑ j, B j y) i x=∑ j, frameNabla a (B j) i x := by
  have p (q) : matPartial (fun y => ∑ j, B j y) q x=∑ j, matPartial (B j) q x := by
    funext b k
    simp only [matPartial,Matrix.of_apply,Matrix.sum_apply]
    exact partial_sum_at (f:=fun j y => B j y b k) (fun j => d j b k) _
  simp_rw [nabla_of_cov ha m]
  unfold cov
  simp only [p,Matrix.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,Finset.smul_sum]
  exact Finset.sum_comm

theorem lich_sum (ha : 0<a) (m : x∈chart a) (h : ∀ j, C2 (B j) x) :
    tensorLichnerowicz a (fun y => ∑ j, B j y) x=∑ j, tensorLichnerowicz a (B j) x := by
  have d (i : Fin 4) : frameNabla a (fun y => ∑ j, B j y) i=ᶠ[𝓝 x]
      fun y => ∑ j, frameNabla a (B j) i y := by
    filter_upwards [(isOpen_chart a).mem_nhds m,eventually_all.mpr fun j => C2_near (h j)] with y my dy
    exact nabla_sum ha my (fun j => FD_of_C2 (dy j)) i
  have r (i) : frameNabla a (frameNabla a (fun y => ∑ j, B j y) i) i x=
      ∑ j, frameNabla a (frameNabla a (B j) i) i x := by
    rw [frameNabla_germ a (d i)]
    exact nabla_sum ha m (B:=fun j => frameNabla a (B j) i) (fun j => nabla_diff ha m (h j) i) i
  have cv : curvatureAction a (x 0) (∑ j, B j x)=∑ j, curvatureAction a (x 0) (B j x) := by
    simp only [curvatureAction_formula,Matrix.mul_sum,Finset.sum_mul,Finset.smul_sum]
    exact Finset.sum_comm
  have tr (i) : (∑ k, frameConnection a (x 0) i k i • frameNabla a (fun y => ∑ j, B j y) k x)=
      ∑ j, ∑ k, frameConnection a (x 0) i k i • frameNabla a (B j) k x := by
    simp only [nabla_sum ha m (fun j => FD_of_C2 (h j)),Finset.smul_sum]
    exact Finset.sum_comm
  simp only [tensorLichnerowicz,frameRoughLaplacian,r,tr,cv,Finset.smul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  congr 2 <;> exact Finset.sum_comm

def rightSum (v : Fin 3 → Fin 3 → ℝ) (B : Fin 3 → Field) (x : Space4) :=
  ∑ j, rightQuaternion (v j)*B j x

theorem lich_rightSum (ha : 0<a) (m : x∈chart a) (h : ∀ j, C2 (B j) x)
    (v : Fin 3 → Fin 3 → ℝ) :
    tensorLichnerowicz a (rightSum v B) x=∑ j, rightQuaternion (v j)*tensorLichnerowicz a (B j) x := by
  have d (j) : C2 (fun y => rightQuaternion (v j)*B j y) x := by
    intro k l
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum (fun b _ => contDiffAt_const.mul (h j b l))
  unfold rightSum
  rw [lich_sum ha m d]
  exact Finset.sum_congr rfl fun j _ => lich_right ha m (h j) _

end Ricci5.EguchiHanson.AngularForms.FrameJet
