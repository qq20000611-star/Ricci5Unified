import Ricci5.KummerFlatHodgeKernel
import Mathlib.MeasureTheory.Function.L2Space

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Haar volume and the L² dual estimate for test functions supported near a point of
the actual covering four-torus. All norms on torus coordinates are the product sup norm. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace Ricci5.Kummer.FlatHodge

local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

abbrev flatVolume : Measure Torus :=
  Measure.pi (fun _ : Fin 4 => (AddCircle.haarAddCircle : Measure UnitAddCircle))

theorem flatVolume_eq_volume : flatVolume=(volume : Measure Torus) := by
  have h : (volume : Measure UnitAddCircle)=AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T:=1))
  change Measure.pi _=Measure.pi (fun _ : Fin 4 => (volume : Measure UnitAddCircle))
  rw [h]

theorem flatVolume_closedBall (p : Torus) {r : ℝ} (hr : 0≤r) (hsmall : 2*r≤1) :
    flatVolume.real (closedBall p r)=(2*r)^4 := by
  rw [flatVolume_eq_volume,measureReal_def,closedBall_pi p hr,volume_pi_pi]
  simp only [AddCircle.volume_closedBall,min_eq_right hsmall,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,ENNReal.toReal_pow,ENNReal.toReal_ofReal (mul_nonneg zero_le_two hr)]

private theorem pairing_ae (f : C(Torus,ℂ)) (u : Lp ℂ 2 flatVolume) :
    (fun x => inner ℂ (((star f).toLp 2 flatVolume ℂ) x) (u x)) =ᵐ[flatVolume] (fun x => f x*u x) := by
  filter_upwards [ContinuousMap.coeFn_toLp (μ:=flatVolume) (p:=2) (𝕜:=ℂ) (star f)] with x hx
  simp only [hx,ContinuousMap.star_apply,RCLike.inner_apply,starRingEnd_apply,star_star,mul_comm]

theorem pairing_integrable (f : C(Torus,ℂ)) (u : Lp ℂ 2 flatVolume) :
    Integrable (fun x => f x*u x) flatVolume :=
  (L2.integrable_inner ((star f).toLp 2 flatVolume ℂ) u).congr (pairing_ae f u)

theorem pairing_sub (f g : C(Torus,ℂ)) (u : Lp ℂ 2 flatVolume) :
    (∫ x, (f-g) x*u x ∂flatVolume)=(∫ x, f x*u x ∂flatVolume)-(∫ x, g x*u x ∂flatVolume) := by
  simp only [ContinuousMap.sub_apply,sub_mul,integral_sub (pairing_integrable f u) (pairing_integrable g u)]

/-- Cauchy-Schwarz supplies the square root of the actual volume (2r)^4. -/
theorem localized_pairing_bound (p : Torus) {r A : ℝ} (hr : 0≤r) (hsmall : 2*r≤1) (hA : 0≤A)
    (f : C(Torus,ℂ)) (hbound : ∀ x, ‖f x‖≤A) (hoff : ∀ x, x∉closedBall p r → f x=0)
    (u : Lp ℂ 2 flatVolume) :
    ‖∫ x, f x*u x ∂flatVolume‖≤A*(2*r)^2*‖u‖ := by
  let g := (star f).toLp 2 flatVolume ℂ
  have hdual : inner ℂ g u=∫ x, f x*u x ∂flatVolume := by
    rw [L2.inner_def]; exact integral_congr_ae (pairing_ae f u)
  let B := closedBall p r
  have hB : MeasurableSet B := measurableSet_closedBall
  let b := indicatorConstLp 2 hB (measure_ne_top flatVolume B) (A:ℝ)
  have hnorm : ‖g‖≤‖b‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ContinuousMap.coeFn_toLp (μ:=flatVolume) (p:=2) (𝕜:=ℂ) (star f),
      (indicatorConstLp_coeFn (p:=2) (hs:=hB) (hμs:=measure_ne_top flatVolume B) (c:=A))] with x h₁ h₂
    change ‖((star f).toLp 2 flatVolume ℂ) x‖≤‖indicatorConstLp 2 hB (measure_ne_top flatVolume B) A x‖
    rw [h₁,h₂,ContinuousMap.star_apply,norm_star]
    by_cases hx : x∈B
    · simpa only [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg hA] using hbound x
    · rw [Set.indicator_of_notMem hx,hoff x hx,norm_zero,norm_zero]
  have hb : ‖b‖=A*(2*r)^2 := by
    rw [show b=indicatorConstLp 2 hB (measure_ne_top flatVolume B) A from rfl,
      norm_indicatorConstLp (by norm_num) (by norm_num),Real.norm_eq_abs,abs_of_nonneg hA,
      flatVolume_closedBall p hr hsmall]
    norm_num only [ENNReal.toReal_ofNat]
    congr 1
    rw [←Real.rpow_natCast_mul (mul_nonneg zero_le_two hr),show (4:ℕ)*(1/(2:ℝ))=2 from by norm_num]
    norm_num
  rw [←hdual]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hnorm.trans_eq hb) (norm_nonneg _))

end Ricci5.Kummer.FlatHodge
