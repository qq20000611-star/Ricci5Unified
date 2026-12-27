import Ricci5.KummerSchauderCoefficients

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform interior estimates use only lower derivative norms of the
translated solutions and a single frozen matrix. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
noncomputable section
open Set Function Metric
open scoped NNReal
namespace Ricci5.Analysis
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Analysis.Parabolic.Euclidean
private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev B := BoundedContinuousFunction X ℝ

private theorem heatBound_mono {u v : B} (h : ‖u‖≤‖v‖) :
    heatSupSchauderConst 1 u≤heatSupSchauderConst 1 v := by
  have c₁ := heatC1_nonneg (V:=X)
  have c₂ := heatC2_nonneg (V:=X)
  have c₃ := heatC3_nonneg (V:=X)
  have hs : heatScale 1=1 := by norm_num [heatScale]
  unfold heatSupSchauderConst
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    rcases j with _|j
    · exact h
    rcases j with _|j
    · change Real.toNNReal ((heatScale 1)⁻¹ * heatC1 X * ‖u‖) ≤ Real.toNNReal ((heatScale 1)⁻¹ * heatC1 X * ‖v‖)
      rw [hs,inv_one,one_mul]
      exact Real.toNNReal_mono (mul_le_mul_of_nonneg_left h c₁)
    · change Real.toNNReal ((1:ℝ)⁻¹ * heatC2 X * ‖u‖) ≤ Real.toNNReal ((1:ℝ)⁻¹ * heatC2 X * ‖v‖)
      rw [inv_one,one_mul]
      exact Real.toNNReal_mono (mul_le_mul_of_nonneg_left h c₂)
  · apply Finset.sum_le_sum
    intro j _
    simp only [heatD2SupHolderConst,hs,inv_one,one_mul,mul_one]
    exact max_le_max (mul_le_mul_of_nonneg_left (Real.toNNReal_mono (mul_le_mul_of_nonneg_left h c₂)) (by norm_num))
      (Real.toNNReal_mono (mul_le_mul_of_nonneg_right h c₃))

theorem frozen_schauder_mono (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.PosDef) {α K S K' S' : ℝ≥0}
    (ha : α<1) (hk : K≤K') (hs : S≤S') {u v : B} (hn : ‖u‖≤‖v‖) :
    spdLaplacianSchauderConst A hA α K S u ≤ spdLaplacianSchauderConst A hA α K' S' v := by
  have hinc : spdLaplacianSchauderConst A hA α K S v ≤ spdLaplacianSchauderConst A hA α K' S' v := by
    rw [←add_tsub_cancel_of_le hk,←add_tsub_cancel_of_le hs,
      spdLaplacianSchauderConst_add_source ha]
    exact le_add_right le_rfl
  apply le_trans _ hinc
  let L := spdSqrtEquiv A hA
  have vh : ‖linPullBoundedContinuousFunction L u‖≤‖linPullBoundedContinuousFunction L v‖ := by
    simpa only [norm_linPullBoundedContinuousFunction] using (show ‖u‖≤‖v‖ from hn)
  have H := heatBound_mono vh
  unfold spdLaplacianSchauderConst contDiffHolderLinearEquivConst laplacianSchauderConst
  dsimp only
  gcongr <;> exact H

theorem frozen_hessian_holder (a : Fin 4 → Fin 4 → B) (x₀ : X)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.PosDef) (atBase : ∀ i j, a i j x₀=A i j)
    {α K M Ku Kdu Kd Md : ℝ≥0} (ha : 0<α) (h₁ : α<1)
    (co : ∀ i j, HolderWith K α (a i j : X → ℝ))
    (osc : ∀ i j x, ‖a i j x₀-a i j x‖≤(M:ℝ))
    (small : spdLaplacianSchauderDefectConst A hA α (16*(M+K)) (16*M)<1)
    (u : B) (du : BoundedContinuousFunction X (X →L[ℝ] ℝ))
    (ddu : BoundedContinuousFunction X (X →L[ℝ] X →L[ℝ] ℝ))
    (ud : ∀ x, HasFDerivAt (u : X → ℝ) (du x) x)
    (udd : ∀ x, HasFDerivAt (du : X → X →L[ℝ] ℝ) (ddu x) x)
    (hu : HolderWith Ku α (u : X → ℝ)) (hd : HolderWith Kdu α (du : X → X →L[ℝ] ℝ))
    (hh : HolderWith Kd α (ddu : X → X →L[ℝ] X →L[ℝ] ℝ)) (bd : ∀ x, ‖ddu x‖≤(Md:ℝ))
    (eqn : ∀ x∈ball (0:X) 1, variableMatrixLap a ddu x=0) :
    let pos : Matrix.PosDef (fun i j => a i j x₀) := (show (fun i j => a i j x₀)=A from funext fun i => funext (atBase i)).symm ▸ hA
    let C := variableBallInteriorSchauderConst (0:X) (show (0:ℝ)≤3/4 by norm_num) (show (3/4:ℝ)<1 by norm_num)
      a x₀ pos α (fun i j => ‖a i j‖₊) (fun _ _ => K) (fun _ _ => M) 0 Kdu
      (ballCutoffFDeriv2HolderConst (0:X) (show (0:ℝ)≤3/4 by norm_num) (show (3/4:ℝ)<1 by norm_num)) Ku 0 u du
    HolderWith C α ((closedBall (0:X) (1/2)).domRestrict (ddu : X → X →L[ℝ] X →L[ℝ] ℝ)) := by
  intro pos C
  have eqA : (fun i j => a i j x₀)=A := funext fun i => funext (atBase i)
  have sum₂ (k : ℝ≥0) : (∑ _i : Fin 4, ∑ _j : Fin 4, k)=16*k := by simp; ring
  have small' : spdLaplacianSchauderDefectConst (fun i j => a i j x₀) pos α
      (∑ _i : Fin 4, ∑ _j : Fin 4, (M+K)) (∑ _i : Fin 4, ∑ _j : Fin 4, M)<1 := by
    rw [sum₂,sum₂]; simpa only [eqA] using small
  have zeroH : HolderWith (0:ℝ≥0) α ((0:B) : X → ℝ) := HolderWith.const
  have gauge := variable_coefficient_ball_interior_schauder_estimate_of_global_small_coefficient_oscillation
    (show (0:ℝ)≤1/2 by norm_num) (show (1/2:ℝ)<3/4 by norm_num) (show (3/4:ℝ)<1 by norm_num) ha h₁
    a x₀ pos (0:B) u du ddu ud udd eqn (fun _ _ => K) (fun _ _ => M) co osc zeroH hd hu hh bd small'
  have top := topSpatialJet_holderWith_restrict gauge
  intro x y
  have ex := hessianCurryEquiv_iteratedFDeriv_two (u : X → ℝ) _ _ ud udd x.val
  have ey := hessianCurryEquiv_iteratedFDeriv_two (u : X → ℝ) _ _ ud udd y.val
  change edist (ddu x.val) (ddu y.val)≤_
  rw [←ex,←ey,(hessianCurryEquiv X ℝ).isometry.edist_eq]
  exact top x y

end Ricci5.Analysis
