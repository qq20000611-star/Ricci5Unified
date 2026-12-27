import Ricci5.KummerIntrinsicLow

/-! # Levi-Civita transformation up to second derivatives of a coordinate map -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry Matrix
open scoped ContDiff
variable {g h : MetricField} {F P : Space5 → Space5} {x : Space5}
  {z : ℝ} {u : Space4}

private theorem frame_symm (c : Low g h F x) (p i j : Index5) :
    frameDerivative F h i x p j = frameDerivative F h j x p i := by
  have hc := contDiffAt_pi.mp c.smooth p
  simp only [frameDerivative, Matrix.add_apply, pulledConnection, Matrix.mul_apply, along_apply,
    connectionMatrix, Finset.sum_mul]
  apply congrArg₂ (·+·)
  · exact partials_commute hc i j
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [christoffel_symm c.target p a b]
    ring

private theorem comp_metric_deriv (c : Low g h F x) (i : Index5) :
    matD (fun y => h (F y)) i x =
      (pulledConnection F h i x)ᵀ * h (F x) + h (F x) * pulledConnection F h i x := by
  have he : matD (fun y => h (F y)) i x = ∑ a, jac F x a i • matD h a (F x) := by
    ext k l
    simp only [matD, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact partial_comp ((c.target.smooth k l).differentiableAt (by norm_num)) (c.smooth.differentiableAt (by norm_num)) i
  rw [he]
  simp only [metricMatrix_derivative c.target, pulledConnection, along, Matrix.transpose_sum,
    Matrix.transpose_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, Finset.sum_add_distrib]

private theorem metric_frame (c : Low g h F x) (i : Index5) :
    let J := jac F x
    let H := h (F x)
    let W := Jᵀ * H * frameDerivative F h i x
    matD g i x = Wᵀ + W := by
  have hJ : EntryDiff (jac F) x := fun k l => (jac_one c.smooth k l).differentiableAt (by norm_num)
  have hH : EntryDiff (fun y => h (F y)) x := fun k l =>
    ((c.target.smooth k l).differentiableAt (by norm_num)).comp x (c.smooth.differentiableAt (by norm_num))
  have ht : (h (F x))ᵀ = h (F x) := by ext k l; exact real_metric_symm c.target.at_point l k
  dsimp only
  rw [matD_congr c.metric, matD_mul (hJ.transpose.mul hH) hJ, matD_mul hJ.transpose hH,
    matD_transpose, comp_metric_deriv c]
  simp only [frameDerivative, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose, ht]
  noncomm_ring

theorem Low.first (c : Low g h F x) (p i j : Index5) :
    firstKind g x p i j = ((jac F x)ᵀ * h (F x) * frameDerivative F h i x) p j := by
  let J := jac F x
  let H := h (F x)
  let M (s : Index5) := Jᵀ * H * frameDerivative F h s x
  have hm (s k l : Index5) : partialDeriv (fun y => g y k l) s x = M s l k + M s k l :=
    congrFun (congrFun (metric_frame c s) k) l
  have hs (s k l : Index5) : M s k l = M l k s := by
    change (∑ a, (Jᵀ*H) k a * frameDerivative F h s x a l) = _
    exact Finset.sum_congr rfl fun a _ => congrArg (_ * ·) (frame_symm c a s l)
  unfold firstKind
  rw [hm, hm, hm]
  linarith only [hs j p i, hs p i j, hs p j i]

set_option maxRecDepth 4096 in
/-- J Γᵍᵢ = ∂ᵢJ + (∑ₐ Jᵃᵢ Γʰₐ) J. In particular the second derivative of a
nonlinear coordinate change enters the connection identity. -/
theorem Low.connection (c : Low g h F x) (i : Index5) :
    jac F x * connectionMatrix g i x = frameDerivative F h i x := by
  let J := jac F x
  let H := h (F x)
  let M (s : Index5) := Jᵀ * H * frameDerivative F h s x
  have hf (p j : Index5) : firstKind g x p i j = M i p j := c.first p i j
  have he : (g x)*connectionMatrix g i x = M i := by
    ext p j
    exact (lower_gamma c.pos p i j).trans (hf p j)
  have hu : IsUnit (Jᵀ*H).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact c.jac_unit.mul (isUnit_iff_ne_zero.mpr c.target.at_point.det_pos.ne')
  apply Matrix.mul_right_injective_of_inv (Jᵀ*H)⁻¹ (Jᵀ*H) ((Jᵀ*H).nonsing_inv_mul hu)
  change (Jᵀ*H)*(J*connectionMatrix g i x) = M i
  rw [← Matrix.mul_assoc]
  exact (congrArg (· * connectionMatrix g i x) c.metric.self_of_nhds.symm).trans he

end Ricci5.Intrinsic
