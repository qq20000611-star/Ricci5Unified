import Ricci5.KummerChartWeakFourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Polynomial Fourier decay of every required order, without assuming
pointwise continuity of the input. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open scoped FourierTransform RealInnerProductSpace
open Real

theorem jetDirections_orthonormal (i : Fin 4) :
    jetDirections i = EuclideanSpace.basisFun (Fin 4) ℝ i := by
  rw [EuclideanSpace.basisFun_apply]
  apply waveWindow.injective
  rw [jetDirections,ContinuousLinearEquiv.apply_symm_apply]
  change tangentBasis i = windowLinear (WithLp.ofLp (EuclideanSpace.single i (1:ℝ)))
  rw [tangentBasis,Module.Basis.map_apply]
  change windowLinear ((Pi.basisFun ℝ (Fin 4)) i) = _
  apply congrArg windowLinear
  funext j
  simp [Pi.basisFun_apply,PiLp.single_apply,Pi.single_apply]

theorem chart_frequency_le (ξ : Space) :
    ‖ξ‖ ≤ ∑ i, ‖(2 * π * Complex.I * (⟪jetDirections i,ξ⟫ : ℂ))‖ := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  calc
    _ = ‖∑ i, ⟪b i,ξ⟫ • b i‖ := by rw [b.sum_repr']
    _ ≤ ∑ i, ‖⟪b i,ξ⟫ • b i‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [jetDirections_orthonormal,norm_smul,b.norm_eq_one,mul_one,norm_mul,
        Complex.norm_real,norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,
        Real.norm_eq_abs π,abs_of_pos Real.pi_pos]
      apply le_mul_of_one_le_left (norm_nonneg _)
      norm_num
      linarith [Real.pi_gt_three]

theorem ChartOrder.fourier_decay {n : ℕ} {f : C2 → ℝ} (h : ChartOrder n f)
    (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ : Space, (1 + ‖ξ‖)^n * ‖𝓕 (chartLift f) ξ‖ ≤ B := by
  induction n generalizing f with
  | zero =>
    refine ⟨∫ x, ‖chartLift f x‖,integral_nonneg (fun _ => norm_nonneg _),?_⟩
    intro ξ
    rw [pow_zero,one_mul,Real.fourier_eq]
    apply (norm_integral_le_integral_norm _).trans
    simp only [Circle.norm_smul,le_refl]
  | succ n ih =>
    obtain ⟨B,nb,b⟩ := ih h.previous hc
    have der (i : Fin 4) : ∃ g, ChartWeakDerivative f (tangentBasis i) g ∧
        HasCompactSupport g := by
      have z := h
      rw [ChartOrder] at z
      obtain ⟨_,d,_⟩ := z.2 i
      obtain ⟨g,dg,sub⟩ := d.support_rep
      exact ⟨g,dg,hc.isCompact.of_isClosed_subset (isClosed_tsupport _) sub⟩
    choose g dg cg using der
    choose C nc c using fun i => ih (h.derivative (dg i)) (cg i)
    refine ⟨B + ∑ i, C i,add_nonneg nb (Finset.sum_nonneg fun i _ => nc i),?_⟩
    intro ξ
    rw [pow_succ,mul_add,mul_one,add_mul]
    apply add_le_add (b ξ)
    have z := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (chart_frequency_le ξ) (pow_nonneg (show 0 ≤ 1+‖ξ‖ by positivity) n))
      (norm_nonneg (𝓕 (chartLift f) ξ))
    apply z.trans
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have e := c i ξ
    rw [(dg i).fourier h.mem hc (cg i),norm_mul,←mul_assoc] at e
    exact e

theorem chartFourier_moment {f : C2 → ℝ} (hf : ∀ n, ChartOrder n f)
    (hc : HasCompactSupport f) (m : ℕ) :
    Integrable (fun ξ : Space => ‖ξ‖ ^ m * ‖𝓕 (chartLift f) ξ‖) := by
  obtain ⟨B,nb,bd⟩ := (hf (m+5)).fourier_decay hc
  have cf : Continuous (𝓕 (chartLift f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (chartLift_integrable (hf 0).mem hc)
  have it : Integrable (fun ξ : Space => (1 + ‖ξ‖)^(-(5:ℝ))) :=
    integrable_one_add_norm (by norm_num [Space])
  apply (it.const_mul B).mono' ((continuous_norm.pow m).mul cf.norm).aestronglyMeasurable
  apply ae_of_all
  intro ξ
  change ‖‖ξ‖ ^ m * ‖𝓕 (chartLift f) ξ‖‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) m) (norm_nonneg _)),
    Real.rpow_neg (show 0 ≤ 1+‖ξ‖ by positivity),
    show (5:ℝ) = ↑(5:ℕ) from by norm_num,Real.rpow_natCast,←div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have e := bd ξ
  rw [pow_add,mul_right_comm] at e
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖ξ‖ ≤ 1+‖ξ‖) m) (norm_nonneg _))
    (by positivity)).trans e

end Ricci5.Kummer.Forms.IndependentMarking
