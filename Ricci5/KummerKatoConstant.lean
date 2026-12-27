import Ricci5.KummerKatoPole

/-! # From frame derivatives to constancy on the fundamental Euler box -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

theorem frame_span (m : x ∈ chart 1) (v : Space4) :
    ∑ i, (Matrix.of (adaptedForm 1 x) *ᵥ v) i • frameDirection 1 x i = v := by
  have detG := (metric_posDef one_pos m).det_pos.ne'
  rw [adapted_metric one_pos m,Matrix.det_mul,Matrix.det_transpose] at detG
  have k : IsUnit (Matrix.of (adaptedForm 1 x)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp detG).1)
  apply Matrix.mulVec_injective_of_isUnit k
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul,adapted_frameDirection one_pos m]
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem grad_zero (m : x ∈ chart 1) (h : grad f x = 0) : fderiv ℝ f x = 0 := by
  ext v
  have e (i : Fin 4) : fderiv ℝ f x (frameDirection 1 x i) = 0 := congrFun h i
  rw [← frame_span m v,map_sum]
  simp [e]

theorem box_const (h : ∀ y ∈ regularBox 1, DifferentiableAt ℝ f (coords y))
    (p : ∀ y ∈ regularBox 1, grad f (coords y) = 0) :
    ∃ a : ℝ, ∀ y ∈ regularBox 1, f (coords y) = a := by
  have k : Differentiable ℝ coords := by
    apply differentiable_pi.mpr
    intro i
    fin_cases i <;> simp [coords] <;> fun_prop
  have d : DifferentiableOn ℝ (f ∘ coords) (regularBox 1) :=
    fun y m => ((h y m).comp y (k y)).differentiableWithinAt
  have z (y) (m : y ∈ regularBox 1) : fderivWithin ℝ (f ∘ coords) (regularBox 1) y = 0 := by
    rw [fderivWithin_of_isOpen (open_box _) m,fderiv_comp _ (h y m) (k y),
      grad_zero (coords_chart m) (p y m)]
    rfl
  have c : Convex ℝ (regularBox 1) :=
    (convex_Ioi _).prod ((convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _)))
  let u : EulerShell := (2,Real.pi/2,Real.pi,Real.pi)
  have a : u ∈ regularBox 1 := by
    simp only [u,regularBox,Set.mem_prod,Set.mem_Ioi,Set.mem_Ioo]
    exact ⟨by norm_num,⟨by positivity,by linarith [Real.pi_pos]⟩,⟨Real.pi_pos,by linarith [Real.pi_pos]⟩,Real.pi_pos,by linarith [Real.pi_pos]⟩
  exact ⟨f (coords u),fun _ m => c.is_const_of_fderivWithin_eq_zero d z m a⟩

end Ricci5.Kato
