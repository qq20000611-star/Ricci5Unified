import Ricci5.KummerWorldRepresentation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Composition and local inversion of spatial metric changes -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.World

open Motion LocalMetric HeatGauge
variable {X : Type*} [TopologicalSpace X] {t s u T : ℝ}
  {p q : ℝ × X} {z y : Z} {x w : Space5} {a b : X}

variable {A B C : Tile X} {U : Set ℝ} {F G : Map}

open Metric
variable {f g : ℝ → X} {L : Atlas X U} {I K : Set ℝ}

variable {D : Strip X U} {σ : Space5 → X} {P Q : Space5 → Space5}

variable {g₁ g₂ g₃ : MetricField}

theorem compose (r : MetricChangeAt g₁ g₂ P x) (q : MetricChangeAt g₂ g₃ Q (P x)) :
    MetricChangeAt g₁ g₃ (Q ∘ P) x := by
  refine ⟨r.source,q.target,q.smooth.comp x r.smooth,?_⟩
  filter_upwards [r.near,r.smooth.continuousAt.eventually q.near] with y l k
  rw [jac_comp (l.smooth.differentiableAt (by norm_num)) (k.smooth.differentiableAt (by norm_num)),
    l.metric.self_of_nhds]
  dsimp only
  rw [k.metric.self_of_nhds,transpose_mul]
  simp only [Matrix.mul_assoc,Function.comp_apply]

theorem j_apply (d : DifferentiableAt ℝ P x) (v : Space5) :
    jac P x *ᵥ v = fderiv ℝ P x v := by
  have e (i j : Index5) : jac P x i j = fderiv ℝ P x (Pi.single j 1) i := by
    have a := (hasFDerivAt_apply (𝕜:=ℝ) i (P x)).comp x d.hasFDerivAt
    exact congrArg (fun L : Space5 →L[ℝ] ℝ => L (Pi.single j 1)) a.fderiv
  have u : v = ∑ i, v i • (Pi.single i 1 : Space5) := by ext; simp [Finset.sum_apply,Pi.single_apply]
  funext i
  conv => rhs; rw [u,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,e]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem local_inverse (d : ContDiffAt ℝ 3 P x) (u : IsUnit (jac P x).det) :
    ∃ Q : Space5 → Space5, Q (P x) = x ∧ ContDiffAt ℝ 3 Q (P x) ∧
      ∀ᶠ y in 𝓝 (P x), P (Q y) = y := by
  have a := d.differentiableAt (by norm_num)
  have b : Function.Injective (fderiv ℝ P x) := by
    intro v w e
    apply Matrix.mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr u)
    rw [j_apply a,j_apply a,e]
  let B := (LinearEquiv.ofInjectiveEndo (fderiv ℝ P x).toLinearMap b).toContinuousLinearEquiv
  have h : HasFDerivAt P (B : Space5 →L[ℝ] Space5) x := a.hasFDerivAt
  have n : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  let E := d.toOpenPartialHomeomorph P h n
  refine ⟨d.localInverse h n,d.localInverse_apply_image h n,d.to_localInverse h n,?_⟩
  filter_upwards [E.open_target.mem_nhds (d.image_mem_toOpenPartialHomeomorph_target h n)] with y l
  exact E.right_inv l

theorem invert (r : MetricChangeAt g₁ g₂ P x) :
    ∃ Q, MetricChangeAt g₂ g₁ Q (P x) ∧ Q (P x) = x := by
  obtain ⟨Q,e,d,u⟩ := local_inverse r.smooth r.jac_unit
  have w : ∀ᶠ y in 𝓝 (P x), MetricChangeAt g₁ g₂ P (Q y) :=
    d.continuousAt.eventually (by rw [e]; exact r.near)
  refine ⟨Q,⟨r.target,by rw [e]; exact r.source,d,?_⟩,e⟩
  filter_upwards [w,d.eventually (by norm_num),eventually_eventually_nhds.mpr u] with y l k h
  have j := jac_near (P:=P ∘ Q) (Q:=id) h
  rw [jac_comp (k.differentiableAt (by norm_num)) (l.smooth.differentiableAt (by norm_num)),
    jac_id] at j
  rw [l.metric.self_of_nhds]
  dsimp only
  rw [h.self_of_nhds,←Matrix.mul_assoc,←Matrix.mul_assoc,←transpose_mul,
    j,transpose_one,one_mul,Matrix.mul_assoc,j,mul_one]

end Ricci5.World
