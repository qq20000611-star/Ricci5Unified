import Ricci5.KummerPeriodParity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A version of the period differential on the full fibre. The
volume measure is frozen at the observation, as is the negative form.
Only the derivative of the moving positive form against that fixed
form needs an integrable majorant on a parameter neighborhood. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric
open scoped Matrix.Norms.Operator
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {t : ℝ}

structure Family (μ : Measure X) (t : ℝ) where
  g : ℝ → X → Mat4
  v : X → Mat4
  A : ℝ → X → Mat4
  D : ℝ → X → Mat4
  B : X → Mat4
  ρ : ℝ → X → ℝ
  k : X → ℝ
  r : ℝ
  radius : 0<r
  bound : X → ℝ
  int : Integrable bound μ
  measurable : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x => wedge (A s x) (B x)) μ
  measD : AEStronglyMeasurable (fun x => pair (D t x) (B x)) μ
  regular : ∀ᵐ x ∂μ, g t x=1 ∧ HasDerivAt (fun s => g s x) (v x) t ∧
    (v x)ᵀ=v x ∧ ρ t x=1 ∧ HasDerivAt (fun s => ρ s x) (k x) t ∧ NegativeForm (B x)
  localData : ∀ᵐ x ∂μ, ∀ s∈Metric.ball t r,
    PositiveForm (g s x) (ρ s x) (A s x) ∧
    HasDerivAt (fun u => A u x) (D s x) s ∧ |pair (D s x) (B x)|≤bound x

namespace Family
variable (f : Family μ t)

def period (s : ℝ) := ∫ x, wedge (f.A s x) (f.B x) ∂μ
def integrand (x : X) := tensorPair (f.v x) (J (f.A t x) (f.B x))

theorem vanishing : (fun x => wedge (f.A t x) (f.B x))=ᵐ[μ] fun _ => 0 := by
  filter_upwards [f.regular,f.localData] with x h p
  obtain ⟨g,_,_,r,_,neg⟩ := h
  have pos := (p t (Metric.mem_ball_self f.radius)).1
  have e := pos.2 _ neg.1
  rw [g,r,weighted,raised,inv_one,Matrix.one_mul,Matrix.mul_one,one_mul] at e
  linarith [neg.2 _ pos.1]

theorem form_deriv :
    ∀ᵐ x ∂μ, ∀ s∈Metric.ball t f.r,
      HasDerivAt (fun u => wedge (f.A u x) (f.B x)) (-pair (f.D s x) (f.B x)) s := by
  filter_upwards [f.regular,f.localData] with x h p
  obtain ⟨_,_,_,_,_,neg⟩ := h
  intro s hs
  have d := (test (f.B x)).hasFDerivAt.comp_hasDerivAt s (p s hs).2.1
  apply d.neg.congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds hs] with u hu
  exact neg.2 _ (p u hu).1.1

theorem pointwise : (fun x => -pair (f.D t x) (f.B x))=ᵐ[μ]
    (fun x => (-1/2:ℝ)*f.integrand x) := by
  filter_upwards [f.regular,f.localData,f.form_deriv] with x h p d
  obtain ⟨g,dg,s,r,dr,neg⟩ := h
  have ht : t∈Metric.ball t f.r := Metric.mem_ball_self f.radius
  have b : ∀ᶠ u in 𝓝 t, PositiveForm (f.g u x) (f.ρ u x) (f.A u x) :=
    by
      filter_upwards [Metric.ball_mem_nhds t f.radius] with u hu
      exact (p u hu).1
  have e := wedge_deriv g dg s (p t ht).2.1 r dr b neg
  unfold integrand
  rw [(d t ht).unique e]
  ring

theorem variation : Integrable f.integrand μ ∧
    HasDerivAt f.period ((-1/2:ℝ)*(∫ x, f.integrand x ∂μ)) t := by
  have init := (integrable_zero X ℝ μ).congr f.vanishing.symm
  have b : ∀ᵐ x ∂μ, ∀ s∈Metric.ball t f.r, ‖-pair (f.D s x) (f.B x)‖≤f.bound x := by
    filter_upwards [f.localData] with x h
    intro s hs
    rw [norm_neg,Real.norm_eq_abs]
    exact (h s hs).2.2
  obtain ⟨v,d⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s x => wedge (f.A s x) (f.B x)) (F':=fun s x => -pair (f.D s x) (f.B x))
    (Metric.ball_mem_nhds t f.radius) f.measurable init f.measD.neg b f.int f.form_deriv
  constructor
  · apply (v.const_mul (-2:ℝ)).congr
    filter_upwards [f.pointwise] with x h
    change (-2:ℝ)*(-pair (f.D t x) (f.B x))=f.integrand x
    rw [h]
    ring
  · rw [integral_congr_ae f.pointwise,integral_const_mul] at d
    exact d

end Family

end Ricci5.PeriodMoments.PeriodForm
