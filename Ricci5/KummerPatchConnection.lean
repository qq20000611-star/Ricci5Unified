import Ricci5.KummerPatchCalculus

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On the four-dimensional patches the metric pullback determines the
inhomogeneous Levi-Civita connection change by torsion-freeness. -/

noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder.Change
open Ricci5.LocalMetric (partialDeriv christoffel RegularAt firstKind firstKind_symmetric gamma_vec
  partials_commute real_metric_symm lower_gamma)

def along (F : E → E) (B : I → MetricField) (i : I) (x : E) : Square :=
  ∑ a, jac F x a i • B a (F x)
def pulledConnection (F : E → E) (h : MetricField) := along F (connectionMatrix h)
def frameDerivative (F : E → E) (h : MetricField) (i : I) (x : E) : Square :=
  matD (jac F) i x + pulledConnection F h i x * jac F x

variable {g h : MetricField} {F : E → E} {x : E}

theorem along_apply (B : I → MetricField) (F : E → E) (i : I) (x : E) (k l : I) :
    along F B i x k l = ∑ a, jac F x a i * B a (F x) k l := by
  simp only [along, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

set_option maxRecDepth 4096 in
theorem christoffel_symm (hg : RegularAt g x) (p i j : I) : christoffel g x p i j = christoffel g x p j i := by
  have he : (fun a => firstKind g x a i j) = (fun a => firstKind g x a j i) :=
    funext fun a => firstKind_symmetric hg a i j
  exact congrFun ((gamma_vec g x i j).trans ((congrArg ((g x)⁻¹ *ᵥ ·) he).trans (gamma_vec g x j i).symm)) p

theorem frame_symm (c : MetricChangeAt g h F x) (p i j : I) :
    frameDerivative F h i x p j = frameDerivative F h j x p i := by
  have hc := (contDiffAt_pi.mp c.smooth p).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)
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

theorem comp_metric_deriv (c : MetricChangeAt g h F x) (i : I) :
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

theorem metric_frame (c : MetricChangeAt g h F x) (i : I) :
    let J := jac F x
    let H := h (F x)
    let W := Jᵀ * H * frameDerivative F h i x
    matD g i x = Wᵀ + W := by
  have hJ : EntryDiff (jac F) x := fun k l => (jac_smooth c.smooth k l).differentiableAt (by norm_num)
  have hH : EntryDiff (fun y => h (F y)) x := fun k l =>
    ((c.target.smooth k l).differentiableAt (by norm_num)).comp x (c.smooth.differentiableAt (by norm_num))
  have ht : (h (F x))ᵀ = h (F x) := by ext k l; exact real_metric_symm c.target.at_point l k
  dsimp only
  rw [matD_congr c.metric, matD_mul (hJ.transpose.mul hH) hJ, matD_mul hJ.transpose hH,
    matD_transpose, comp_metric_deriv c]
  simp only [frameDerivative, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose, ht]
  noncomm_ring

set_option maxRecDepth 4096 in
/-- J Γᵍᵢ = ∂ᵢJ + (∑ₐ Jᵃᵢ Γʰₐ) J. In particular the second derivative of a
nonlinear coordinate change enters the connection identity. -/
theorem MetricChangeAt.connection (c : MetricChangeAt g h F x) (i : I) :
    jac F x * connectionMatrix g i x = frameDerivative F h i x := by
  let J := jac F x
  let H := h (F x)
  let M (s : I) := Jᵀ * H * frameDerivative F h s x
  have hm (s k l : I) : partialDeriv (fun y => g y k l) s x = M s l k + M s k l :=
    congrFun (congrFun (metric_frame c s) k) l
  have hs (s k l : I) : M s k l = M l k s := by
    change (∑ a, (Jᵀ*H) k a * frameDerivative F h s x a l) = _
    exact Finset.sum_congr rfl fun a _ => congrArg (_ * ·) (frame_symm c a s l)
  have hf (p j : I) : firstKind g x p i j = M i p j := by
    unfold firstKind
    rw [hm, hm, hm]
    linarith only [hs j p i, hs p i j, hs p j i]
  have he : (g x)*connectionMatrix g i x = M i := by
    ext p j
    exact (lower_gamma c.source.at_point p i j).trans (hf p j)
  have hu : IsUnit (Jᵀ*H).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact c.jac_unit.mul (isUnit_iff_ne_zero.mpr c.target.at_point.det_pos.ne')
  apply Matrix.mul_right_injective_of_inv (Jᵀ*H)⁻¹ (Jᵀ*H) ((Jᵀ*H).nonsing_inv_mul hu)
  change (Jᵀ*H)*(J*connectionMatrix g i x) = M i
  rw [← Matrix.mul_assoc]
  exact (congrArg (· * connectionMatrix g i x) c.metric.self_of_nhds.symm).trans he

end Ricci5.Kummer.Schauder.SecondOrder.Change
