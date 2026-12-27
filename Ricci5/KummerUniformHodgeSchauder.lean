import Ricci5.KummerUniformDerivativeCover
import Ricci5.KummerFinitePhysicalForcing

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On every sufficiently degenerate background, a single finite physical
forcing norm controls the global weighted length and C^{0,α} of the first
derivatives in a cover of physical, normalized coordinate cubes. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder

private theorem real_form_scale (t : ℝ) (w : C2 → C2) (j : I) (x : E) :
    ComplexChart.realForm (fun q => t • w q) j x=t*ComplexChart.realForm w j x := by
  simp only [ComplexChart.realForm,map_smul,smul_eq_mul]

private theorem scale_frame (L : C2 →L[ℂ] C2) (t : ℝ) (q : C2) : L (t • q)=t • L q :=
  (L.restrictScalars ℝ).map_smul t q

theorem physical_values_smul (P : BackgroundScale) (δ t : ℝ) (u : OneForm) (c : LocalPatch) (j : I) :
    c.values P δ (t • u) j=t • c.values P δ u j := by
  cases c with
  | core b s p =>
    have cap q : capNormal P.a δ (t • u) b s q=t • capNormal P.a δ u b s q := by
      simp only [capNormal,CapHodgeScale.pull,representative_smul,map_smul]; exact smul_comm .. 
    have form : CenteredCap.pullForm p (capNormal P.a δ (t • u) b s)=
        (fun q => t • CenteredCap.pullForm p (capNormal P.a δ u b s) q) := by
      funext q; simp only [CenteredCap.pullForm,cap,scale_frame]
    funext x; simp only [LocalPatch.values,coreReal,form,real_form_scale,Pi.smul_apply,smul_eq_mul]
  | shell b s r z =>
    have cone q : coneNormal r δ (t • u) b s q=t • coneNormal r δ u b s q := by
      simp only [coneNormal,dilation,inLift_real_smul]; rw [smul_comm r t,smul_comm (multiplier r δ) t]
    have form : inFrame z (coneNormal r δ (t • u) b s)=(fun q => t • inFrame z (coneNormal r δ u b s) q) := by
      funext q; simp only [inFrame,cone,scale_frame]
    funext x; simp only [LocalPatch.values,shellReal,form,real_form_scale,Pi.smul_apply,smul_eq_mul]
  | window v =>
    funext x; simp only [LocalPatch.values,windowReal,representative_smul,coneComponent_smul,Pi.smul_apply]

theorem physical_gradient_smul (P : BackgroundScale) (δ t : ℝ) (u : OneForm) (c : LocalPatch) (j i : I) (x : E) :
    chartGrad (c.values P δ (t • u)) j i x=t*chartGrad (c.values P δ u) j i x := by
  simp only [chartGrad,LocalMetric.partialDeriv,physical_values_smul,fderiv_const_smul_field,
    Pi.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem GradientBound.smul {P δ α u c h A} (bound : GradientBound P δ α u c h A) {t : ℝ} (ht : 0≤t) :
    GradientBound P δ α (t • u) c h (t*A) := by
  intro j i
  refine ⟨fun x hx => ?_,fun x hx y hy => ?_⟩
  · rw [physical_gradient_smul,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left ((bound j i).1 x hx) ht
  · rw [physical_gradient_smul,physical_gradient_smul,←mul_sub,abs_mul,abs_of_nonneg ht,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((bound j i).2 x hx y hy) ht

/-- Both constants and the lower bound for the normalized chart radius are
independent of the three degeneration parameters. A point is represented in
the inner quarter of a cube, and the estimate holds on the entire inner half.
The chart is chosen before the section. -/
theorem uniform_hodge_schauder {δ α : ℝ} (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1) :
    ∃ ε d C₀ C₁ : ℝ, 0<ε ∧ 0<d ∧ 0<C₀ ∧ 0<C₁ ∧ ∀ (P : BackgroundScale), SmallScale P ε →
      ∀ y : Resolved, ∃ (c : LocalPatch) (h : ℝ), d≤h ∧ h≤1 ∧ Admissible P h c ∧
      (∃ x∈closedBall (0:E) (h/4), AtCoordinate P y x c) ∧ ∀ {u : OneForm} (hu : SmoothInCharts u),
        let B := smoothForcingNorm P (hδ'.le.trans zero_le_one) hα.le hα'.le hu
        (∀ z : Resolved, Real.sqrt (mass P δ u z)≤C₀*B) ∧ GradientBound P δ α u c h (C₁*B) := by
  obtain ⟨ε,C,hε,hC,zeroOrder⟩ := uniform_weighted_apriori hδ hδ' hα hα'
  obtain ⟨η,d,K,hη,hd,hK,selection⟩ := uniform_normalized_gradient_cover δ (C^2) hα hα'
  refine ⟨min ε η,d,C,K,lt_min hε hη,hd,hC,hK,?_⟩
  intro P small y
  have lower (v : ℝ) (hv : min ε η≤v) : SmallScale P v :=
    ⟨small.1.trans_le hv,small.2.1.trans_le hv,small.2.2.trans_le hv⟩
  have inside := lower ε (min_le_left _ _)
  obtain ⟨c,h,hh,h1,ok,coord,grad⟩ := selection P (lower η (min_le_right _ _)) y
  refine ⟨c,h,hh,h1,ok,coord,?_⟩
  intro u hu
  let B := smoothForcingNorm P (hδ'.le.trans zero_le_one) hα.le hα'.le hu
  have hB : 0≤B := norm_nonneg _
  have data : ForcingBound P δ α (physicalForcing P δ u) B := forcingData_bound _
  have normMass {v : OneForm} (sm : SmoothInCharts v) (rhs : ForcingBound P δ α (physicalForcing P δ v) 1) :
      Bounded P δ (C^2) v := by
    intro z
    have bound := zeroOrder P inside v 1 sm zero_le_one rhs z
    rw [mul_one] at bound
    have square := mul_self_le_mul_self (Real.sqrt_nonneg _) bound
    simpa only [←pow_two,Real.sq_sqrt (mass_nonneg P δ v z)] using square
  refine ⟨zeroOrder P inside u B hu hB data,?_⟩
  by_cases pos : B=0
  · rw [pos] at data
    have van : u=0 := (bounded_zero_iff P δ u).mp (fun z => by
      have bound := zeroOrder P inside u 0 hu le_rfl data z
      rw [mul_zero] at bound
      exact le_of_not_gt fun hp => (Real.sqrt_pos.mpr hp).not_ge bound)
    have unit := data.mono zero_le_one
    have H := (grad u hu (normMass hu unit) unit).smul (t:=0) le_rfl
    change GradientBound P δ α u c h (K*B)
    have annihilates : (0:ℝ) • u=0 := by
      funext z; ext v; change (0:ℝ) • u z v=0; exact zero_smul .. 
    rw [annihilates,zero_mul] at H
    rwa [pos,mul_zero,van]
  · have inv := (inv_pos.mpr (lt_of_le_of_ne hB (Ne.symm pos))).le
    have unit := physical_bound_smul data inv
    rw [inv_mul_cancel₀ pos] at unit
    have sm := hu.smul B⁻¹
    have H := (grad (B⁻¹ • u) sm (normMass sm unit) unit).smul hB
    change GradientBound P δ α u c h (K*B)
    rwa [smul_inv_smul₀ pos,mul_comm B K] at H

end Ricci5.Kummer.Concentration
