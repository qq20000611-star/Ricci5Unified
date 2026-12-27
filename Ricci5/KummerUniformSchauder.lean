import Ricci5.KummerSchauderBound

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The same interior Hessian bound applies to a whole family with
the same frozen matrix and bounded lower order data. The members can
have different (even unbounded) global second-derivative norms. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
noncomputable section
open Set Function Metric
open scoped NNReal BoundedContinuousFunction RealInnerProductSpace
namespace Ricci5.Analysis
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Analysis.Parabolic.Euclidean
private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev B := BoundedContinuousFunction X ℝ

theorem common_interior_hessian_bound (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.PosDef)
    {α K M Ku Kdu : ℝ≥0} (ha : 0<α) (h₁ : α<1)
    (small : spdLaplacianSchauderDefectConst A hA α (16*(M+K)) (16*M)<1)
    (J : Fin 4 → Fin 4 → ℝ≥0) (U D : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (a : Fin 4 → Fin 4 → B) (x₀ : X), (∀ i j, a i j x₀=A i j) →
      (∀ i j, ‖a i j‖₊≤J i j) → (∀ i j, HolderWith K α (a i j : X → ℝ)) →
      (∀ i j x, ‖a i j x₀-a i j x‖≤(M:ℝ)) →
      ∀ (u : B) (du : BoundedContinuousFunction X (X →L[ℝ] ℝ))
        (ddu : BoundedContinuousFunction X (X →L[ℝ] X →L[ℝ] ℝ)),
      ‖u‖₊≤U → ‖du‖₊≤D → (∀ x, HasFDerivAt (u : X → ℝ) (du x) x) →
      (∀ x, HasFDerivAt (du : X → X →L[ℝ] ℝ) (ddu x) x) →
      HolderWith Ku α (u : X → ℝ) → HolderWith Kdu α (du : X → X →L[ℝ] ℝ) →
      (∃ Kd Md : ℝ≥0, HolderWith Kd α (ddu : X → X →L[ℝ] X →L[ℝ] ℝ) ∧ ∀ x, ‖ddu x‖≤(Md:ℝ)) →
      (∀ x∈ball (0:X) 1, variableMatrixLap a ddu x=0) →
      HolderWith C α ((closedBall (0:X) (1/2)).domRestrict (ddu : X → X →L[ℝ] X →L[ℝ] ℝ)) := by
  let h₀ : (0:ℝ)≤3/4 := by norm_num
  let hR : (3/4:ℝ)<1 := by norm_num
  let χ := ballCutoffBoundedContinuousFunction (0:X) h₀ hR
  let dχ := ballCutoffFDerivBoundedContinuousFunction (0:X) h₀ hR
  let d₂ := Real.toNNReal (ballCutoffFDeriv2Bound (3/4) 1)
  let h₂ := ballCutoffFDeriv2HolderConst (0:X) h₀ hR
  let F₁ := variableCutoffSourceHolderConst J (fun _ _ => K)
    (ballCutoffHolderConst (3/4) 1) 0 (ballCutoffFDerivHolderConst (3/4) 1) Kdu h₂ Ku
    ‖dχ‖₊ D d₂ U χ (0:B)
  let F₀ := variableCutoffSourceSupConst J ‖dχ‖₊ D d₂ U χ (0:B)
  let v : B := BoundedContinuousFunction.const X ((‖χ‖₊*U:ℝ≥0):ℝ)
  let denom := 1-spdLaplacianSchauderDefectConst A hA α (16*(M+K)) (16*M)
  refine ⟨spdLaplacianSchauderConst A hA α F₁ F₀ v/denom,?_⟩
  intro a x₀ same op hco osc u du ddu ub db ud udd hu hd hess eqn
  obtain ⟨Kd,Md,hh,bn⟩ := hess
  have estimate := frozen_hessian_holder a x₀ A hA same ha h₁ hco osc small u du ddu ud udd hu hd hh bn eqn
  apply HolderWith.mono estimate
  let L : Fin 4 → Fin 4 → ℝ≥0 := fun i j => ‖a i j‖₊
  have kbound : variableBallCutoffSourceHolderConst (0:X) h₀ hR L (fun _ _ => K) 0 Kdu h₂ Ku (0:B) u du≤F₁ := by
    unfold variableBallCutoffSourceHolderConst F₁ variableCutoffSourceHolderConst matrixCutoffCommutatorHolderConst
    dsimp only [dχ,d₂,χ,L]
    gcongr <;> first | apply op | apply ub | apply db
  have sbound : variableBallCutoffSourceSupConst (0:X) h₀ hR L (0:B) u du≤F₀ := by
    unfold variableBallCutoffSourceSupConst F₀ variableCutoffSourceSupConst matrixCutoffCommutatorSupConst
    dsimp only [dχ,d₂,χ,L]
    gcongr <;> first | apply op | apply ub | apply db
  have valbound : ‖cutoffValue χ u‖≤‖v‖ := by
    have hv : ‖v‖=((‖χ‖₊*U:ℝ≥0):ℝ) := by simp [v]
    rw [hv]
    apply (norm_cutoffValue_le χ u).trans
    change ((‖χ‖₊*‖u‖₊:ℝ≥0):ℝ)≤((‖χ‖₊*U:ℝ≥0):ℝ)
    exact_mod_cast mul_le_mul_of_nonneg_left ub (by positivity)
  have eA : (fun i j => a i j x₀)=A := funext fun i => funext (same i)
  have sum₂ (k : ℝ≥0) : (∑ _i : Fin 4, ∑ _j : Fin 4, k)=16*k := by simp; ring
  unfold variableBallInteriorSchauderConst
  simp only [eA,sum₂,denom]
  exact div_le_div_of_nonneg_right (frozen_schauder_mono A hA h₁ kbound sbound valbound) (by positivity)

end Ricci5.Analysis
