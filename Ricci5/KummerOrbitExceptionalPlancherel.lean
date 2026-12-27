import Ricci5.KummerOrbitExceptionalThirdOrder
import Mathlib.Analysis.Fourier.LpSpace

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

open scoped FourierTransform RealInnerProductSpace
open Real

theorem chartFourier_L2 {f : Space → ℂ} (hi : Integrable f) (hm : MemLp f 2) :
    MemLp (𝓕 f) 2 := by
  let u := hm.toLp f
  have cf : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  let w : Lp ℂ 2 (volume : Measure Space) := 𝓕 u
  have eq : 𝓕 f =ᵐ[volume] ⇑w := by
    apply ae_eq_of_integral_contDiff_smul_eq cf.locallyIntegrable
      ((Lp.memLp w).locallyIntegrable (by norm_num))
    intro φ hs hc
    let ψ : Wave := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hs)
    simp only [Complex.real_smul]
    change (∫ x, ψ x * 𝓕 f x) = ∫ x, ψ x * w x
    rw [←chartFourier_flip ψ.integrable hi,←SchwartzMap.fourier_coe]
    have e := congrArg (fun T => T ψ) (Lp.fourier_toTemperedDistribution_eq u)
    rw [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply] at e
    apply Eq.trans _ e
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    change 𝓕 ψ x * f x = 𝓕 ψ x * (hm.toLp f) x
    rw [hx]
  exact (memLp_congr_ae eq).mpr (Lp.memLp _)


theorem ChartOrder.weighted_fourier {n : ℕ} {f : C2 → ℝ} (h : ChartOrder n f)
    (hc : HasCompactSupport f) :
    MemLp (fun ξ : Space => (1+‖ξ‖)^n * ‖𝓕 (chartLift f) ξ‖) 2 := by
  induction n generalizing f with
  | zero =>
    have m : MemLp (chartLift f) 2 :=
      (Complex.ofRealCLM.lipschitzWith.comp_memLp (map_zero Complex.ofRealCLM) h.mem).comp_measurePreserving
        waveWindow_measure
    simpa only [pow_zero,one_mul] using (chartFourier_L2 (chartLift_integrable h.mem hc) m).norm
  | succ n ih =>
    have base := ih h.previous hc
    have der (i : Fin 4) : ∃ g, ChartWeakDerivative f (tangentBasis i) g ∧
        HasCompactSupport g := by
      have z := h
      rw [ChartOrder] at z
      obtain ⟨_,d,_⟩ := z.2 i
      obtain ⟨g,dg,sub⟩ := d.support_rep
      exact ⟨g,dg,hc.isCompact.of_isClosed_subset (isClosed_tsupport _) sub⟩
    choose g dg cg using der
    let G (i) (ξ : Space) := (1+‖ξ‖)^n * ‖𝓕 (chartLift (g i)) ξ‖
    have mg : MemLp (fun ξ => ∑ i, G i ξ) 2 :=
      memLp_finsetSum Finset.univ (f:=G) (fun i _ => ih (h.derivative (dg i)) (cg i))
    have cf : Continuous (𝓕 (chartLift f)) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ (chartLift_integrable h.mem hc)
    apply (base.add mg).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    filter_upwards with ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Pi.add_apply,pow_succ,mul_add,mul_one,add_mul]
    apply add_le_add le_rfl
    have z := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (chart_frequency_le ξ) (pow_nonneg (show 0 ≤ 1+‖ξ‖ by positivity) n))
      (norm_nonneg (𝓕 (chartLift f) ξ))
    apply z.trans
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    unfold G
    conv_rhs => rw [(dg i).fourier h.mem hc (cg i),norm_mul,←mul_assoc]
    exact le_rfl

end Ricci5.Kummer.Forms.IndependentMarking
