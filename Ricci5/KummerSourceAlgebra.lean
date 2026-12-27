import Ricci5.KummerSchauderApproximation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The chart part of the weighted source bound is subadditive and
absolutely homogeneous already for arbitrary one-forms. -/
noncomputable section
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder

private theorem sourceLift_sub (u v : OneForm) (b : Tip) (s : Bool) (q : C2) :
    inLift (u-v) b s q = inLift u b s q - inLift v b s q := by
  simp only [inLift,FibreWeight.coefficients,representative_sub,ContinuousLinearMap.comp_apply,
    covMap_apply,covPair]
  apply Prod.ext <;> dsimp <;> ring

theorem physical_values_sub (P : BackgroundScale) (δ : ℝ) (u v : OneForm)
    (c : LocalPatch) (j : I) :
    c.values P δ (u-v) j = c.values P δ u j - c.values P δ v j := by
  funext x
  cases c with
  | core b s p =>
    simp only [LocalPatch.values,coreReal,ComplexChart.realForm,CenteredCap.pullForm,
      capNormal,CapHodgeScale.pull,representative_sub,map_sub,smul_sub,Pi.sub_apply]
  | shell b s r z =>
    simp only [LocalPatch.values,shellReal,ComplexChart.realForm,inFrame,coneNormal,
      dilation,sourceLift_sub,smul_sub,map_sub,Pi.sub_apply]
  | window t =>
    simp only [LocalPatch.values,windowReal,representative_sub,Pi.sub_apply]
    fin_cases j <;> simp [coneComponent] <;> ring

namespace Physical
variable {P : BackgroundScale} {ν α F G : ℝ} {u v : OneForm}

theorem SourceCharts.sub (hu : SourceCharts P ν α u F) (hv : SourceCharts P ν α v G) :
    SourceCharts P ν α (u-v) (F+G) := by
  intro c r hr hr' ok k
  obtain ⟨a,b⟩ := hu c r hr hr' ok k
  obtain ⟨a',b'⟩ := hv c r hr hr' ok k
  have diff (x : E) : sourceValues P ν (u-v) c k x =
      sourceValues P ν u c k x - sourceValues P ν v c k x := by
    rw [sourceValues,physical_values_sub]; rfl
  have ab (s t : ℝ) : |s-t| ≤ |s| + |t| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le s (-t)
  constructor
  · intro x hx
    rw [diff,add_div]
    exact (ab _ _).trans (add_le_add (a x hx) (a' x hx))
  · intro x hx y hy
    rw [diff,diff,sub_sub_sub_comm,add_div,add_mul]
    exact (ab _ _).trans (add_le_add (b x hx y hy) (b' x hx y hy))

theorem SourceCharts.smul_abs (hu : SourceCharts P ν α u F) (t : ℝ) :
    SourceCharts P ν α (t • u) (|t| * F) := by
  intro c r hr hr' ok k
  obtain ⟨v,d⟩ := hu c r hr hr' ok k
  have scale (x : E) : sourceValues P ν (t • u) c k x = t * sourceValues P ν u c k x := by
    rw [sourceValues,physical_values_smul]
    rfl
  constructor
  · intro x hx
    rw [scale,abs_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (v x hx) (abs_nonneg _)
  · intro x hx y hy
    rw [scale,scale,← mul_sub,abs_mul,mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (d x hx y hy) (abs_nonneg _)

end Physical
end Ricci5.Kummer.Concentration
