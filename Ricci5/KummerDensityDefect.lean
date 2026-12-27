import Ricci5.KummerCoreArithmetic
import Ricci5.KummerMetricMeasure

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The approximate determinant has a genuine defect on every one of the
sixteen caps, even though its uniform norm vanishes with the gluing scale. -/
noncomputable section
open Set Function MeasureTheory
namespace Ricci5.Kummer
open CapMetric Radial CanonicalForm

theorem radial_density_drops {a S : ℝ} (ha : 0<a) (hS : 0<S) :
    ∃ x∈Icc S (2*S), density a S x<1 := by
  by_contra! hh
  have h := intervalIntegral.integral_nonneg (μ:=volume) (show S≤2*S by linarith)
    (f:=fun x => x*(density a S x-1)) (fun x hx => mul_nonneg (hS.le.trans hx.1) (sub_nonneg.mpr (hh x hx)))
  rw [integrated_defect a hS] at h
  linarith [pow_pos ha 4]

namespace BackgroundScale

theorem density_nonconstant_on_cap (P : BackgroundScale) (b : Tip) :
    ∃ p q : affineDomain, P.relativeDensity (chartParam b false p)=1 ∧
      P.relativeDensity (chartParam b false q)<1 := by
  obtain ⟨x,hx,hd⟩ := radial_density_drops P.ha P.hS
  have hx₀ := P.hS.trans_le hx.1
  have hx₁ := (hx.2.trans_lt P.fit).trans (by core_bound : (coreRadius/2)^2<coreRadius^2)
  let p : affineDomain := ⟨(0,0),by unfold affineDomain; core_bound⟩
  let q : affineDomain := ⟨(0,(x:ℂ)),by simpa [affineDomain,abs_of_pos hx₀] using hx₁⟩
  refine ⟨p,q,?_,?_⟩
  · exact (P.relativeDensity_cap _ _ _).trans (bolt_values P.a P.hS 0).2
  · rw [P.relativeDensity_cap b false q]
    simpa [q,capD,radiusSq,CapMetric.weight,abs_of_pos hx₀] using hd

theorem no_constant_rescaling (P : BackgroundScale) (b : Tip) (c : ℝ) (hc : 0<c) :
    ¬∃ d : ℝ, ∀ p : affineDomain, c*P.relativeDensity (chartParam b false p)=d := by
  obtain ⟨p,q,hp,hq⟩ := P.density_nonconstant_on_cap b
  rintro ⟨d,h⟩
  have he := (h q).trans (h p).symm
  rw [hp] at he
  exact (mul_lt_mul_of_pos_left hq hc).ne he

theorem uniform_relativeDensity (P : BackgroundScale) (y : Resolved) :
    |P.relativeDensity y-1|≤P.a^4*cutoffDerivativeBound/(2*P.S^2) := by
  have hM := cutoffDerivativeBound_spec
  obtain ⟨i,p,rfl,h⟩ := active_charts_cover P.fit y
  cases i with
  | window =>
    rw [P.relativeDensity_exterior h,sub_self,abs_zero]
    exact div_nonneg (mul_nonneg (by positivity) hM.1) (by positivity)
  | cap b s =>
    change affineDomain at p
    change |P.relativeDensity (chartParam b s p)-1|≤_
    rw [P.relativeDensity_cap]
    rcases (radiusSq_nonneg p).eq_or_lt with he|hx
    · unfold capD
      rw [←he,(inner_model P.a P.hS P.hS).2,sub_self,abs_zero]
      exact div_nonneg (mul_nonneg (by positivity) hM.1) (by positivity)
    · exact density_error _ _ P.hS hx hM.1 hM.2

end BackgroundScale
end Ricci5.Kummer
