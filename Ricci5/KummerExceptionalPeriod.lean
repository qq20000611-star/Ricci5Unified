import Ricci5.KummerCoreArithmetic
import Ricci5.KummerGlobalBackground
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The tangent metric of each exceptional curve and the integral of its
affine area coefficient over the complex plane, in Euclidean normalization. -/
noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure Real
open scoped Manifold
namespace Ricci5.Kummer
open CapMetric CanonicalForm

def boltParameter (s : ℂ) : affineDomain := ⟨(s,0),by unfold affineDomain; core_bound⟩
def exceptionalLine (b : Tip) (side : Bool) (s : ℂ) := chartParam b side (boltParameter s)

theorem exceptionalLine_blowdown (b : Tip) (side : Bool) (s : ℂ) :
    blowdown (exceptionalLine b side s)=tipPoint b := by
  apply (denominator_zero_iff _ _).mp
  simpa only [exceptionalLine,radiusSq,boltParameter,norm_zero,zero_mul] using (cap_radius_data b side (boltParameter s)).2

theorem exceptionalLine_components (b : Tip) (side : Bool) (s v : ℂ) :
    (((ChartIndex.cap b side).atParam (boltParameter s)).components
      (mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) s v))=(v,0) := by
  let i := ChartIndex.cap b side
  let F := i.atParam (boltParameter s)
  letI : Nonempty i.domain := ⟨boltParameter s⟩
  let L : ℂ → C2 := fun z => (z,0)
  have hL : HasFDerivAt L ((ContinuousLinearMap.id ℂ ℂ).prod 0) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const (0:ℂ) s)
  have he : F.chart ∘ exceptionalLine b side=L := by
    funext z
    exact i.chart_param (boltParameter z)
  have hi : exceptionalLine b side=i.chart.symm ∘ L := by
    funext z
    exact (i.chart_symm_param (boltParameter z)).symm
  have hs : L s∈i.chart.target := i.chart_target.symm ▸ (boltParameter s).property
  have hdiff : MDifferentiableAt 𝓘(ℂ) complexModel (exceptionalLine b side) s := by
    rw [hi]
    exact (mdifferentiableAt_atlas_symm i.mem_atlas hs).comp s hL.differentiableAt.mdifferentiableAt
  have hd := mfderiv_comp (I:=𝓘(ℂ)) (I':=complexModel) (I'':=complexModel) s
    (mdifferentiableAt_atlas F.mem_atlas F.in_source) hdiff
  rw [he,mfderiv_eq_fderiv,hL.fderiv] at hd
  exact congrArg (fun l : ℂ →L[ℂ] C2 => l v) hd.symm

theorem exceptionalLine_length (P : BackgroundScale) (b : Tip) (side : Bool) (s v : ℂ) :
    P.energy (exceptionalLine b side s) (mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) s v)=
      P.a^2/(CapMetric.weight s)^2*Complex.normSq v := by
  let F := (ChartIndex.cap b side).atParam (boltParameter s)
  have hf : exceptionalLine b side s∈F.index.active P.S := mem_univ _
  let u := mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) s v
  change P.energy ((ChartIndex.cap b side).param (boltParameter s)) u=_
  exact (P.energy_in_frame F hf u).trans (by
    change backgroundEnergy P.a P.S (s,0) (F.components _)=_
    rw [show F.components (mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) s v)=(v,0) from
      exceptionalLine_components b side s v]
    simp [backgroundEnergy,energy,(bolt_values P.a P.hS s).1,vertical,coefficient])

private theorem radial_area_integral (a : ℝ) :
    ∫ r : ℝ in Ioi 0, r*(a^2/(1+r^2)^2)=a^2/2 := by
  let g := fun r : ℝ => -(a^2/2)/(1+r^2)
  have hd (r : ℝ) : HasDerivAt g (r*(a^2/(1+r^2)^2)) r := by
    have hn : 1+r^2≠0 := by positivity
    have d := (hasDerivAt_const r (-(a^2/2))).div (((hasDerivAt_id r).pow 2).const_add 1) hn
    change HasDerivAt (fun x : ℝ => -(a^2/2)/(1+x^2)) _ r at d ⊢
    convert d using 1 <;> dsimp [id] <;> field_simp [hn] <;> ring
  have ht : Tendsto g atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : 2≠0)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hd r)
    (fun r hr => mul_nonneg (le_of_lt hr) (by positivity)) ht]
  simp [g]

theorem exceptional_chart_area (a : ℝ) : (∫ s : ℂ, a^2/(CapMetric.weight s)^2)=π*a^2 := by
  calc
    _ = ∫ x in Ioi (0:ℝ) ×ˢ Ioo (-π) π, x.1*(a^2/(1+x.1^2)^2) := by
      rw [←Complex.integral_comp_polarCoord_symm,polarCoord_target]
      simp only [CapMetric.weight,Complex.normSq_eq_norm_sq,Complex.norm_polarCoord_symm,sq_abs,smul_eq_mul]
    _ = (∫ r in Ioi (0:ℝ), r*(a^2/(1+r^2)^2))*∫ _ in Ioo (-π) π, (1:ℝ) := by
      rw [←setIntegral_prod_mul,volume_eq_prod]
      simp
    _ = _ := by
      rw [radial_area_integral]
      simp only [integral_const,measureReal_restrict_apply MeasurableSet.univ,univ_inter,
        volume_real_Ioo_of_le (a := -π) (b := π) (by linarith [pi_nonneg]),smul_eq_mul,mul_one]
      ring

theorem exceptionalLine_integrated_area (P : BackgroundScale) (b : Tip) (side : Bool) :
    (∫ s : ℂ, P.energy (exceptionalLine b side s) (mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) s (1:ℂ)))=
      π*P.a^2 := by
  simp only [exceptionalLine_length,map_one,mul_one]
  exact exceptional_chart_area P.a

end Ricci5.Kummer
