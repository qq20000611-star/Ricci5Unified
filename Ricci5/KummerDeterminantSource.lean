import Ricci5.KummerRealMetric
import Mathlib.MeasureTheory.Integral.Bochner.Set

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smooth scalar forcing for the linearized complex Monge--Ampère equation
on the real resolved surface. The compatibility constant is explicit for
any finite full-support choice of reference measure. -/
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric

theorem density_smooth (P : BackgroundScale) :
    ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) P.relativeDensity := by
  intro y
  obtain ⟨i,p,rfl,ha⟩ := active_charts_cover P.fit y
  cases i with
  | window t =>
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [((ChartIndex.window t).active_open P.S).mem_nhds ha] with x hx
    exact P.relativeDensity_exterior hx
  | cap b s =>
    let i := ChartIndex.cap b s
    let F := i.atParam p
    letI : Nonempty i.domain := ⟨p⟩
    have hc := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)
    apply ((capD_smooth P.a P.hS).contDiffAt.contMDiffAt.comp _ hc).congr_of_eventuallyEq
    filter_upwards [F.chart.open_source.mem_nhds F.in_source] with x hx
    obtain ⟨z,rfl⟩ := i.source_rep hx
    change P.relativeDensity (chartParam b s z) = capD P.a P.S (F.chart (i.param z))
    rw [P.relativeDensity_cap b s z,show F.chart (i.param z)=z.val from i.chart_param z]

theorem reciprocal_smooth (P : BackgroundScale) :
    ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) (fun y => (P.relativeDensity y)⁻¹) := by
  intro y
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => t⁻¹) (P.relativeDensity y) :=
    contDiffAt_id.inv (P.relativeDensity_positive y).ne'
  exact hr.contMDiffAt.comp y (density_smooth P y)

section Measure
variable [m : MeasurableSpace Resolved]

def massConstant (P : BackgroundScale) (μ : Measure Resolved) : ℝ :=
  (∫ _ : Resolved,(1:ℝ) ∂μ)/(∫ y,(P.relativeDensity y)⁻¹ ∂μ)

def determinantSource (P : BackgroundScale) (μ : Measure Resolved) (y : Resolved) : ℝ :=
  4*(massConstant P μ*(P.relativeDensity y)⁻¹-1)

theorem determinantSource_smooth (P : BackgroundScale) (μ : Measure Resolved) :
    ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) (determinantSource P μ) :=
  (show ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 4*(massConstant P μ*t-1)) by fun_prop).contMDiff.comp
    (reciprocal_smooth P)

theorem massConstant_pos (P : BackgroundScale) (μ : Measure Resolved) [IsFiniteMeasure μ]
    [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] : 0<massConstant P μ := by
  let y : Resolved := bolt 0 Hopf.north
  have h₁ : 0<∫ _ : Resolved,(1:ℝ) ∂μ :=
    (show Continuous (fun _ : Resolved => (1:ℝ)) from continuous_const).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun _ => zero_le_one) (x:=y) (by norm_num)
  have h₂ : 0<∫ x,(P.relativeDensity x)⁻¹ ∂μ :=
    (reciprocal_smooth P).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun x => (inv_pos.mpr (P.relativeDensity_positive x)).le)
      (inv_pos.mpr (P.relativeDensity_positive y)).ne'
  exact div_pos h₁ h₂

theorem determinantSource_mean (P : BackgroundScale) (μ : Measure Resolved) [IsFiniteMeasure μ]
    [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] : (∫ y,determinantSource P μ y ∂μ)=0 := by
  let A := ∫ x,(P.relativeDensity x)⁻¹ ∂μ
  have hn : A≠0 := by
    intro eqn
    have h := massConstant_pos P μ
    change 0<(∫ _ : Resolved,(1:ℝ) ∂μ)/A at h
    simp [eqn] at h
  have hf : Integrable (fun x => (P.relativeDensity x)⁻¹) μ :=
    (reciprocal_smooth P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold determinantSource
  rw [integral_const_mul,integral_sub (hf.const_mul _) (integrable_const _),integral_const_mul]
  change 4*((∫ _ : Resolved,(1:ℝ) ∂μ)/A*A-_) = 0
  rw [div_mul_cancel₀ _ hn,sub_self,mul_zero]

end Measure
end Ricci5.Kummer.RealGeometry
