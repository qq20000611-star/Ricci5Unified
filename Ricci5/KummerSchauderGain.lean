import Ricci5.KummerBoundedDifference
import Ricci5.KummerUniformSchauder
import Ricci5.ChartThirdDerivative

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A classical extra derivative from the homogeneous translated equations on a ball.
The highest norm of each quotient may blow up; only the lower data are used uniformly. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Function Metric
open scoped NNReal BoundedContinuousFunction
namespace Ricci5.Analysis
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Analysis.Parabolic.Euclidean
private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev B := BoundedContinuousFunction X ℝ
private local instance : NormedAddCommGroup (X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private abbrev Hess := X →L[ℝ] X →L[ℝ] ℝ
private local instance : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace

private def hessianIncrement (H : X →ᵇ Hess) (v : X) (r : ℝ) : X →ᵇ Hess :=
  r⁻¹ • (H.compContinuous ⟨fun x => x+r • v,continuous_id.add continuous_const⟩-H)

theorem third_derivative_from_translated_equations
    (u : B) (du : X →ᵇ (X →L[ℝ] ℝ)) (H : X →ᵇ (X →L[ℝ] X →L[ℝ] ℝ))
    (d₁ : ∀ x, HasFDerivAt (u : X → ℝ) (du x) x)
    (d₂ : ∀ x, HasFDerivAt (du : X → X →L[ℝ] ℝ) (H x) x)
    {α K M G₁ G₂ : ℝ≥0} (ha : 0<α) (h₁ : α<1)
    (g₁ : HolderWith G₁ α (du : X → X →L[ℝ] ℝ))
    (g₂ : HolderWith G₂ α (H : X → X →L[ℝ] X →L[ℝ] ℝ))
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.PosDef)
    (small : spdLaplacianSchauderDefectConst A hA α (16*(M+K)) (16*M)<1)
    (J : Fin 4 → Fin 4 → ℝ≥0)
    (equations : ∀ v : X, ‖v‖≤1 → ∀ n : ℕ, ∃ (a : Fin 4 → Fin 4 → B) (x₀ : X),
        (∀ i j, a i j x₀ = A i j) ∧ (∀ i j, ‖a i j‖₊≤J i j) ∧
        (∀ i j, HolderWith K α (a i j : X → ℝ)) ∧ (∀ i j x, ‖a i j x₀-a i j x‖≤(M:ℝ)) ∧
        ∀ x∈ball (0:X) 1, variableMatrixLap (F:=ℝ) a (hessianIncrement H v ((1/2:ℝ)^n)) x=(0:ℝ)) :
    ContDiffOn ℝ 3 (u : X → ℝ) (ball (0:X) (1/4)) := by
  have dg : fderiv ℝ (u : X → ℝ)=(du : X → X →L[ℝ] ℝ) := funext fun x => (d₁ x).fderiv
  have ddg : fderiv ℝ (du : X → X →L[ℝ] ℝ)=(H : X → X →L[ℝ] X →L[ℝ] ℝ) := funext fun x => (d₂ x).fderiv
  have du₁ : ContDiff ℝ 1 (du : X → X →L[ℝ] ℝ) := by
    apply contDiff_one_iff_fderiv.mpr
    exact ⟨fun x => (d₂ x).differentiableAt,ddg.symm ▸ H.continuous⟩
  have u₂ : ContDiff ℝ 2 (u : X → ℝ) := by
    apply (contDiff_succ_iff_fderiv (n:=1)).mpr
    exact ⟨fun x => (d₁ x).differentiableAt,by simp,dg.symm ▸ du₁⟩
  apply third_derivative_of_schauder (U:=ball (0:X) (1/2)) isOpen_ball isOpen_ball
    (ball_subset_ball (by norm_num)) u₂.contDiffOn (show 0<(α:ℝ) from ha)
  intro v
  let θ : ℝ := (4*(1+‖v‖))⁻¹
  have pos : 0<θ := by dsimp [θ]; positivity
  have cap : ‖θ • v‖≤1/4 := by
    rw [norm_smul,Real.norm_of_nonneg pos.le]
    dsimp only [θ]
    rw [←div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [norm_nonneg v]
  let w := θ • v
  obtain ⟨C,interior⟩ := common_interior_hessian_bound A hA (Ku:=G₁*‖w‖₊)
    (Kdu:=G₂*‖w‖₊) ha h₁ small J (‖du‖₊*‖w‖₊) (‖H‖₊*‖w‖₊)
  refine ⟨θ,C,pos,C.coe_nonneg,?_,?_⟩
  · intro x hx n
    have step : ‖halfStep w n‖≤1/4 := by
      rw [halfStep,norm_smul,Real.norm_of_nonneg (pow_nonneg (by norm_num) n)]
      exact (mul_le_of_le_one_left (norm_nonneg w) (pow_le_one₀ (by norm_num) (by norm_num))).trans cap
    rw [mem_ball_zero_iff] at hx ⊢
    linarith [norm_add_le x (halfStep w n)]
  · intro n x hx y hy
    let r : ℝ := (1/2:ℝ)^n
    have hr : r≠0 := pow_ne_zero _ (by norm_num)
    obtain ⟨a,x₀,hx₀,op,co,osc,eqn⟩ := equations w (cap.trans (by norm_num)) n
    obtain ⟨c,hc⟩ := boundedIncrement_holder_each H w r g₂
    have estimate := interior a x₀ hx₀ op co osc (boundedIncrement u w r)
      (boundedIncrement (E:=X) (F:=X →L[ℝ] ℝ) du w r) (hessianIncrement H w r)
      (show ‖boundedIncrement u w r‖₊≤‖du‖₊*‖w‖₊ from boundedIncrement_norm u du w hr d₁)
      (show ‖boundedIncrement du w r‖₊≤‖H‖₊*‖w‖₊ from boundedIncrement_norm du H w hr d₂)
      (boundedIncrement_deriv u du w r d₁) (boundedIncrement_deriv du H w r d₂)
      (boundedIncrement_holder u du w hr d₁ g₁) (boundedIncrement_holder du H w hr d₂ g₂)
      ⟨c,‖boundedIncrement H w r‖₊,hc,(boundedIncrement H w r).norm_coe_le_norm⟩ eqn
    have result := estimate.dist_le ⟨x,ball_subset_closedBall hx⟩ ⟨y,ball_subset_closedBall hy⟩
    change dist (r⁻¹ • (H (x+r • w)-H x)) (r⁻¹ • (H (y+r • w)-H y))≤(C:ℝ)*dist x y^(α:ℝ) at result
    rw [dg,ddg]
    simpa [Set.domRestrict,dyadicQuot,halfStep,boundedIncrement_apply,r,inv_pow,w] using result

end Ricci5.Analysis
